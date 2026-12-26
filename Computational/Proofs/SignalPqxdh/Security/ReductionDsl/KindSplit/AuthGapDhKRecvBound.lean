/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.SoundnessTwoClass
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvSim
import Computational.Proofs.SignalPqxdh.Security.SigHopA

/-!
# Semantic Query Bounds and Advantage Wiring for `a1g2RecvKindProg`

Packages `a1g2RecvKindProg S b` as `a1g2RecvKindDslAdv S b A : GapDhWithSignAdv`, transfers
exact `GapDhWithSign` advantage equality from `fgAuth1KeyGapDhRecvAdv S b A`, and proves
`GapDhWithSignAdv.Bounded` (exact bilinear + quadratic DDH bound `authGdhQueryBudget S b`,
signing bound `2 * min S.N_spk_tot S.N_recv`, and two-class session-split primitive query bound
`gdhPrimQueryBudget S b`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvBound

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget BoundedAdv AuthAdversary Primitives Bytes
  AuthQuery AuthResponse AuthState PrincipalEntry SpkBundleEntry checkAndMarkKyberBaseKeySeen
  authSpec PrimQuery PrimBaseSpec isPrimQuery isPrimQuery₀ isAuthOnlineQuery
  isAuthRoQuery isAuthRoRootQuery isAuthSendQuery isAuthRecvQuery isDdhChalQuery isSigChalQuery
  GapDhWithSign GapDhWithSignAdv)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface pqAuthChalIface sigAndDdhOracle gapDhDdhOracle)
open _root_.SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget
  authChalIfaceDdhQueryWeight samplerZeroQueryWeight PrimBounded primBounded_bind_le
  primBounded_pure' primBounded_primQ primBounded_embedUnif
  FgAuthSimState FgRootEntry fgRootPatch fgAuthStep respAuthDh1CandGdh
  primBounded_findMPrim primBounded_findMPrim_take primBounded_findHonestPrincipalPrim
  primBounded_koskBundleOkPrim primBounded_koskSenderOkPrim primBounded_resolveSigPkPrim)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec FgPatchEntry
  FgPoS fgPatch computeTwoSideOrPairPos computeOptPos mkSecretPos
  lookupSpkSkPrim spkPowsGdh findMGdh findMapMGdh ddhGdhQ primGdhQ unifGdh)
open _root_.SignalPqxdh.Security.FgGapDh1Key (GdhSignSimSpec
  liftGdhToSign unifGdhSign primGdhSignQ sigChalQ runWithGdhSignStep)
open _root_.Proofs.SignalPqxdh.Security (FgAuth1KeySimState FgAuthM5RecvSimState
  fgAuthM5RecvSendGdh fgAuthM5RecvFinishNonIdealGdh fgAuthM5RecvFinishGdh fgAuthM5RecvOPKGdh
  fgAuthM5RecvNoOPKGdh fgAuthM5RecvStep fgAuthM5RecvStepHalt initSendRecDh1CandWithPowsGdh
  extractCdhFromAuthM5Recv fgAuthM5RecvGapDhRunAt fgAuth1KeyGapDhRecvAdv
  fgAuthInitPrin1KeyGdh fgAuthGenSPK1KeyGdh
  primBounded_checkBundleProvenanceExactPrim_m5 primBounded_checkBundleSpkHonIdealPrim_m5
  primBounded_matchIdealAuthHandshakePrim_m5)
open _root_.Proofs.SignalPqxdh.Security.FgGapDh1Key (runWithGdhSignStep_pure
  runWithGdhSignStep_query_inl runWithGdhSignStep_query_inr)
open _root_.ReductionDsl (CostedReduction isQueryBoundP_of_imp isQueryBoundP_or_add onGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (isAuthSessionQ authAdv_gameBound
  authAdv_sessionBound_on a1g_split_prim_eq_gdhPrimQueryBudget
  a1g_isDdhGdh ddhGdh_pure ddhGdh_bind0 ddhGdh_primQ ddhGdh_embedPrim ddhGdh_unif
  ddhGdh_ddhQ ddhGdh_mkSecretPos ddhGdh_twoSide ddhGdh_optPos ddhGdh_findM_weight
  ddhGdh_findMapM_len ddhGdh_spkPows ddhGdh_fgPatch_sess ddhGdh_fgRootPatch_sess
  a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone a1g_phiMain a1g_phiRoot a1g_authPhi
  a1g_phiMain_ro a1g_phiRoot_ro a1g_phiMain_sess a1g_phiRoot_sess
  ddhGdh_step_bind0 ddhGdh_step_pure a1g_RoStepPost a1g_SessStepPost a1g_sessStepPost_refl
  ddhGdh_fgRoQueryAuthGdh ddhGdh_fgRoRootQueryAuthGdh a1g_sum_map_const_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
  (a1g2RecvKindProg_totalDdhQueries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvSim
  (a1g2RecvKindProg_gapDhWithSign_eq a1g2RecvKindProg_sig_bounded
   a1g2RecvKindProg_queryBound_of_forall_sampleAt)

/-- Kind-split Case-A (`DH1`-only) one-key `Auth` `GapDhWithSign` adversary induced by
`a1g2RecvKindProg S b`. -/
@[expose] def a1g2RecvKindDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := (a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

/-- Exact `GapDhWithSign` advantage equality between `a1g2RecvKindDslAdv` and
`fgAuth1KeyGapDhRecvAdv`. -/
theorem a1g2RecvKindDslAdv_gapDhWithSign_eq (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapDhWithSign P isValidDhTriple pow8 (a1g2RecvKindDslAdv S b A) =
      GapDhWithSign P isValidDhTriple pow8 (fgAuth1KeyGapDhRecvAdv S b A) :=
  a1g2RecvKindProg_gapDhWithSign_eq P isValidDhTriple pow8 S b A
    (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)

/-! ## Shared lifting helpers -/

private theorem isQueryBoundP_liftGdhToSign {α : Type} {n : ℕ}
    {p : GdhSimSpec.Domain → Prop} {q : GdhSignSimSpec.Domain → Prop}
    [DecidablePred p] [DecidablePred q]
    (hInl : ∀ bq, q (Sum.inl bq) ↔ p (Sum.inl bq))
    (hInr : ∀ dq, q (Sum.inr (Sum.inr dq)) ↔ p (Sum.inr dq))
    {mx : OracleComp GdhSimSpec α} (h : IsQueryBoundP mx p n) :
    IsQueryBoundP (liftGdhToSign mx) q n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ a n
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    cases t with
    | inl bq =>
      change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>=
        fun u => liftGdhToSign (r u)) q n
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨h.1.imp (fun h0 hq => h0 ((hInl bq).mp hq)) id, fun u => ?_⟩
      by_cases hp : p (Sum.inl bq)
      · simpa [hp, (hInl bq).mpr hp] using ih u (by simpa [hp] using h.2 u)
      · simpa [hp, mt (hInl bq).mp hp] using ih u (by simpa [hp] using h.2 u)
    | inr dq =>
      change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>=
        fun u => liftGdhToSign (r u)) q n
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨h.1.imp (fun h0 hq => h0 ((hInr dq).mp hq)) id, fun u => ?_⟩
      by_cases hp : p (Sum.inr dq)
      · simpa [hp, (hInr dq).mpr hp] using ih u (by simpa [hp] using h.2 u)
      · simpa [hp, mt (hInr dq).mp hp] using ih u (by simpa [hp] using h.2 u)

private theorem mem_support_liftGdhToSign_iff {α : Type} (mx : OracleComp GdhSimSpec α) (x : α) :
    x ∈ support (liftGdhToSign mx) ↔ x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [liftGdhToSign]
  | query_bind t r ih =>
    cases t with
    | inl bq =>
      change x ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>=
        fun u => liftGdhToSign (r u)) ↔ _
      simp [ih]
    | inr dq =>
      change x ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>=
        fun u => liftGdhToSign (r u)) ↔ _
      simp [ih]

/-! ## Bilinear DDH query bound for `fgAuthM5RecvGapDhRunAt` -/

section BilinearDdh

private abbrev isDdhSign (q : GdhSignSimSpec.Domain) : Prop := isDdhChalQuery q = true

private theorem ddhSign_pure {α : Type} (x : α) (n : ℕ) :
    IsQueryBoundP (pure x : OracleComp GdhSignSimSpec α) isDdhSign n := isQueryBoundP_pure _ x n

private theorem ddhSign_bind0 {α β : Type} {n : ℕ}
    {mx : OracleComp GdhSignSimSpec α} {f : α → OracleComp GdhSignSimSpec β}
    (h1 : IsQueryBoundP mx isDdhSign 0) (h2 : ∀ x ∈ support mx, IsQueryBoundP (f x) isDdhSign n) :
    IsQueryBoundP (mx >>= f) isDdhSign n := by simpa using isQueryBoundP_bind h1 h2

private theorem ddhSign_lift {α : Type} {n : ℕ} {mx : OracleComp GdhSimSpec α}
    (h : IsQueryBoundP mx a1g_isDdhGdh n) : IsQueryBoundP (liftGdhToSign mx) isDdhSign n :=
  isQueryBoundP_liftGdhToSign (fun _ => by simp [isDdhSign, isDdhChalQuery, a1g_isDdhGdh])
    (fun _ => by simp [isDdhSign, isDdhChalQuery, a1g_isDdhGdh]) h

private theorem ddhSign_unif {α : Type} (mx : OracleComp unifSpec α) :
    IsQueryBoundP (unifGdhSign mx) isDdhSign 0 := ddhSign_lift (ddhGdh_unif mx)

private theorem ddhSign_primQ (t : PrimQuery) :
    IsQueryBoundP (primGdhSignQ t) isDdhSign 0 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) isDdhSign (Sum.inl (Sum.inr t)) 0).2 (by intro h; cases h)

private theorem ddhSign_sigChalQ (m : Bytes) :
    IsQueryBoundP (sigChalQ m) isDdhSign 0 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) isDdhSign (Sum.inr (Sum.inl (.sign m))) 0).2 (by intro h; cases h)

private theorem ddhGdh_recvStep_bind0 {S : Setup} {α : Type} {n : ℕ}
    {mx : OracleComp GdhSimSpec α}
    {k : α → OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)}
    {P : FgAuthSimState S → Prop} (h1 : IsQueryBoundP mx a1g_isDdhGdh 0)
    (h2 : ∀ x ∈ support mx, IsQueryBoundP (k x) a1g_isDdhGdh n ∧ ∀ p ∈ support (k x), P p.2.sim) :
    IsQueryBoundP (mx >>= k) a1g_isDdhGdh n ∧ ∀ p ∈ support (mx >>= k), P p.2.sim :=
  ⟨ddhGdh_bind0 h1 fun x hx => (h2 x hx).1, fun p hp => by
    rcases (mem_support_bind_iff _ _ _).mp hp with ⟨x, hx, hp⟩; exact (h2 x hx).2 p hp⟩

private theorem ddhGdh_recvStep_pure {S : Setup} (r : AuthResponse) (st : FgAuthM5RecvSimState S)
    (n : ℕ) {P : FgAuthSimState S → Prop} (hP : P st.sim) :
    IsQueryBoundP (pure (r, st) : OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)) a1g_isDdhGdh n ∧
    ∀ p ∈ support (pure (r, st) : OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)), P p.2.sim :=
  ⟨ddhGdh_pure _ n, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hP⟩

private theorem ddhGdh_recvStep_ite {S : Setup} {n : ℕ} {c : Bool} {P : FgAuthSimState S → Prop}
    {t e : OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)}
    (ht : IsQueryBoundP t a1g_isDdhGdh n ∧ ∀ p ∈ support t, P p.2.sim)
    (he : IsQueryBoundP e a1g_isDdhGdh n ∧ ∀ p ∈ support e, P p.2.sim) :
    IsQueryBoundP (if c = true then t else e) a1g_isDdhGdh n ∧
    ∀ p ∈ support (if c = true then t else e), P p.2.sim := by cases c <;> assumption

private theorem ddhSign_recvStep_pure {S : Setup} (r : AuthResponse) (st : FgAuthM5RecvSimState S)
    (n : ℕ) {P : FgAuthSimState S → Prop} (hP : P st.sim) :
    IsQueryBoundP (pure (r, st) : OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S)) isDdhSign n ∧
    ∀ p ∈ support (pure (r, st) : OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S)), P p.2.sim :=
  ⟨ddhSign_pure _ n, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hP⟩

private theorem ddhSign_lift_recv {S : Setup} {n : ℕ} {P : FgAuthSimState S → Prop}
    {f : OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)}
    (hf : IsQueryBoundP f a1g_isDdhGdh n ∧ ∀ p ∈ support f, P p.2.sim) :
    IsQueryBoundP (liftGdhToSign f) isDdhSign n ∧ ∀ p ∈ support (liftGdhToSign f), P p.2.sim :=
  ⟨ddhSign_lift hf.1, fun p hp => hf.2 p ((mem_support_liftGdhToSign_iff _ _).mp hp)⟩

private theorem a1g_sessStepPost_of_eq {S : Setup} {st0 st : FgAuthSimState S}
    (hFg : st.fgL = st0.fgL) (hRt : st.fgRootL = st0.fgRootL) : a1g_SessStepPost st0 st := by
  unfold a1g_SessStepPost a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone
  rw [hFg, hRt]; exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem ddhGdh_fgAuthM5RecvSendGdh (S : Setup) (maxLen : ℕ)
    (sid : _root_.SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bundle : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : Bytes) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 st) a1g_isDdhGdh
      (4 * (a1g_rDone st.sim + a1g_sDone st.sim) + (a1g_rtRDone st.sim + a1g_rtSDone st.sim)) ∧
    ∀ p ∈ support (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 st),
      a1g_SessStepPost st.sim p.2.sim := by
  have hRefl := a1g_sessStepPost_refl st.sim
  unfold fgAuthM5RecvSendGdh
  refine ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hRefl) ?_
  refine ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hRefl) ?_
  cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact ddhGdh_recvStep_pure _ _ _ hRefl
  | some uPair =>
    rcases uPair with ⟨_, uEntry⟩; dsimp only
    refine ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ =>
      ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hRefl) <|
      ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ =>
      ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hRefl) <|
      ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hRefl) <|
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun kemOut _ => ?_
    rcases kemOut with _ | ⟨ss, kemCt⟩
    · exact ddhGdh_recvStep_pure _ _ _ hRefl
    dsimp only
    refine ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun ⟨_, _, _⟩ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ => ddhGdh_recvStep_ite ?_ ?_
    · refine ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun spqrOut _ => ?_
      rcases spqrOut with _ | ⟨_, _, _⟩
      · exact ddhGdh_recvStep_pure _ _ _ hRefl
      exact ddhGdh_recvStep_bind0 (ddhGdh_unif _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
        ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hRefl) (ddhGdh_recvStep_pure _ _ _ hRefl)
    · refine ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos1 _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos2 _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos3 _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_optPos _ _ _) fun pos4? _ => ?_
      have hPatch := ddhGdh_fgPatch_sess maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
      refine ⟨(isQueryBoundP_bind (n := 4 * (a1g_rDone st.sim + a1g_sDone st.sim))
        (m := a1g_rtRDone st.sim + a1g_rtSDone st.sim) hPatch.1 fun ⟨drKey, fgL'⟩ _ =>
        ddhGdh_bind0 (ddhGdh_primQ _) fun dhRatchet _ =>
        ddhGdh_bind0 (ddhGdh_mkSecretPos dhRatchet).1 fun posRatchet _ =>
        (isQueryBoundP_bind (n := a1g_rtRDone st.sim + a1g_rtSDone st.sim) (m := 0)
          (ddhGdh_fgRootPatch_sess maxLen drKey.rootKey posRatchet st.sim.fgRootL).1
          fun ⟨⟨_, _⟩, _⟩ _ =>
          ddhGdh_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_bind0 (ddhGdh_primQ _) fun spqrOut _ => by
            rcases spqrOut with _ | ⟨_, _, _⟩
            · exact ddhGdh_pure _ 0
            · exact ddhGdh_bind0 (ddhGdh_primQ _) fun _ _ =>
                ddhGdh_bind0 (ddhGdh_primQ _) fun _ _ => by split_ifs <;> exact ddhGdh_pure _ 0).mono
          (by omega)).mono (by omega), fun p hp => ?_⟩
      simp only [mem_support_bind_iff] at hp
      rcases hp with ⟨⟨drKey, fgL'⟩, hdk, dhRatchet, _, posRatchet, _, ⟨⟨rk1, ck1_0⟩, fgRootL'⟩, hrk,
        _, _, _, _, spqrOut, _, hp⟩
      have hMR : a1g_SessStepPost st.sim { st.sim with fgL := fgL', fgRootL := fgRootL' } :=
        ⟨hPatch.2 (drKey, fgL') hdk,
         (ddhGdh_fgRootPatch_sess maxLen drKey.rootKey posRatchet st.sim.fgRootL).2 ((rk1, ck1_0), fgRootL') hrk⟩
      rcases spqrOut with _ | ⟨_, _, _⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hMR
      · simp only [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, _, _, hp⟩
        split_ifs at hp <;> (simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hMR)

private theorem ddhGdh_fgAuthM5RecvFinishNonIdealGdh (S : Setup)
    (msg : _root_.SignalPqxdh.PreKeyMsg) (ad : Bytes) (updBase : AuthState S → AuthState S)
    (dk : _root_.SignalPqxdh.DRKey) (rk1 ck1_0 : Bytes) (senderP? : Option (Nat × PrincipalEntry))
    (stP : FgAuthM5RecvSimState S) (st0 : FgAuthSimState S) (hPost : a1g_SessStepPost st0 stP.sim) :
    IsQueryBoundP (fgAuthM5RecvFinishNonIdealGdh S msg ad updBase dk rk1 ck1_0 senderP? stP) a1g_isDdhGdh 0 ∧
    ∀ p ∈ support (fgAuthM5RecvFinishNonIdealGdh S msg ad updBase dk rk1 ck1_0 senderP? stP),
      a1g_SessStepPost st0 p.2.sim := by
  unfold fgAuthM5RecvFinishNonIdealGdh
  refine ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
    ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
    ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun spqr? _ => ?_
  rcases spqr? with _ | ⟨_, _⟩
  · exact ddhGdh_recvStep_pure _ _ 0 hPost
  · refine ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun pt? _ => ?_
    cases pt? with
    | none => exact ddhGdh_recvStep_pure _ _ 0 hPost
    | some _ => cases senderP? <;> exact ddhGdh_recvStep_pure _ _ 0 hPost

private theorem ddhGdh_fgAuthM5RecvFinishGdh (S : Setup) (maxLen : ℕ)
    (msg : _root_.SignalPqxdh.PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS) (updBase : AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) (st0 : FgAuthSimState S)
    (hFgEq : st.sim.fgL = st0.fgL) (hRtEq : st.sim.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry opkPk? ss pos4? updBase st)
      a1g_isDdhGdh (4 * (a1g_rDone st0 + a1g_sDone st0) + (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry opkPk? ss pos4? updBase st),
      a1g_SessStepPost st0 p.2.sim := by
  have hSt0 := a1g_sessStepPost_of_eq hFgEq hRtEq
  unfold fgAuthM5RecvFinishGdh
  refine ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun matched? _ => ?_
  cases matched? with
  | some _ =>
    refine ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
      ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
      ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun spqr? _ => ?_
    rcases spqr? with _ | ⟨_, _⟩
    · exact ddhGdh_recvStep_pure _ _ _ hSt0
    · refine ddhGdh_recvStep_ite ?_ (ddhGdh_recvStep_pure _ _ _ hSt0)
      exact ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun senderP? _ => by
        cases senderP? <;> exact ddhGdh_recvStep_pure _ _ _ hSt0
  | none =>
    refine ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos1 _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos2 _ =>
      ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos3 _ => ?_
    have hPatch := ddhGdh_fgPatch_sess maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    have hPatch1 : IsQueryBoundP (fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL) a1g_isDdhGdh
        (4 * (a1g_rDone st0 + a1g_sDone st0)) := by
      unfold a1g_rDone a1g_sDone; rw [← hFgEq]; exact hPatch.1
    have mkPost : ∀ dkL (hdk : dkL ∈ support (fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL))
        posR rkOut (hrk : rkOut ∈ support (fgRootPatch maxLen dkL.1.rootKey posR st.sim.fgRootL)),
        a1g_SessStepPost st0 { st.sim with fgL := dkL.2, fgRootL := rkOut.2 } := fun dkL hdk posR rkOut hrk => by
      unfold a1g_SessStepPost a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone; dsimp only; rw [← hFgEq, ← hRtEq]
      exact ⟨hPatch.2 dkL hdk, (ddhGdh_fgRootPatch_sess maxLen dkL.1.rootKey posR st.sim.fgRootL).2 rkOut hrk⟩
    refine ⟨(isQueryBoundP_bind (n := 4 * (a1g_rDone st0 + a1g_sDone st0))
      (m := a1g_rtRDone st0 + a1g_rtSDone st0) hPatch1 fun dkL hdk =>
      ddhGdh_bind0 (ddhGdh_twoSide _ _ _ _) fun posR _ => by
        have hRoot1 : IsQueryBoundP (fgRootPatch maxLen dkL.1.rootKey posR st.sim.fgRootL) a1g_isDdhGdh
            (a1g_rtRDone st0 + a1g_rtSDone st0) := by
          unfold a1g_rtRDone a1g_rtSDone; rw [← hRtEq]
          exact (ddhGdh_fgRootPatch_sess maxLen dkL.1.rootKey posR st.sim.fgRootL).1
        refine (isQueryBoundP_bind (n := a1g_rtRDone st0 + a1g_rtSDone st0) (m := 0) hRoot1
          fun rkOut hrk => ddhGdh_bind0 (ddhGdh_embedPrim _) fun senderP? _ => ?_).mono (by omega)
        dsimp only; split_ifs
        · exact ddhGdh_pure _ 0
        · exact (ddhGdh_fgAuthM5RecvFinishNonIdealGdh S msg _ updBase dkL.1 rkOut.1.1 rkOut.1.2
            senderP? _ st0 (mkPost dkL hdk posR rkOut hrk)).1).mono (by omega), fun p hp => ?_⟩
    simp only [mem_support_bind_iff] at hp
    rcases hp with ⟨dkL, hdk, posR, _, rkOut, hrk, senderP?, _, hp⟩
    have hPost := mkPost dkL hdk posR rkOut hrk
    split_ifs at hp
    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hPost
    · exact (ddhGdh_fgAuthM5RecvFinishNonIdealGdh S msg _ updBase dkL.1 rkOut.1.1 rkOut.1.2
        senderP? _ st0 hPost).2 p hp

private theorem ddhGdh_fgAuthM5RecvOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (st : FgAuthM5RecvSimState S) (st0 : FgAuthSimState S)
    (hFgEq : st.sim.fgL = st0.fgL) (hRtEq : st.sim.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgAuthM5RecvOPKGdh S maxLen k j o msg st) a1g_isDdhGdh
      (4 * (a1g_rDone st0 + a1g_sDone st0) + (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgAuthM5RecvOPKGdh S maxLen k j o msg st), a1g_SessStepPost st0 p.2.sim := by
  have hSt0 := a1g_sessStepPost_of_eq hFgEq hRtEq
  unfold fgAuthM5RecvOPKGdh
  refine ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
    ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
    ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ =>
    ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) ?_
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
  | some kp =>
    rcases kp with ⟨_, kEntry⟩
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
    | some bp =>
      rcases bp with ⟨_, bEntry⟩
      cases st.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
      | some op =>
        rcases op with ⟨_, oEntry⟩
        refine ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
          ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
          ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun ss? _ => ?_
        cases ss? with
        | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
        | some ss =>
          exact ddhGdh_recvStep_bind0 (ddhGdh_twoSide _ _ _ _) fun pos4 _ =>
            ddhGdh_fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry (some oEntry.opkPk) ss
              (some pos4) _ st st0 hFgEq hRtEq

private theorem ddhGdh_fgAuthM5RecvNoOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (st : FgAuthM5RecvSimState S) (st0 : FgAuthSimState S)
    (hFgEq : st.sim.fgL = st0.fgL) (hRtEq : st.sim.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgAuthM5RecvNoOPKGdh S maxLen k j l msg st) a1g_isDdhGdh
      (4 * (a1g_rDone st0 + a1g_sDone st0) + (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgAuthM5RecvNoOPKGdh S maxLen k j l msg st), a1g_SessStepPost st0 p.2.sim := by
  have hSt0 := a1g_sessStepPost_of_eq hFgEq hRtEq
  unfold fgAuthM5RecvNoOPKGdh
  refine ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
    ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
    ddhGdh_recvStep_bind0 (ddhGdh_embedPrim _) fun _ _ =>
    ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) ?_
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
  | some kp =>
    rcases kp with ⟨_, kEntry⟩
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
    | some bp =>
      rcases bp with ⟨_, bEntry⟩
      refine ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
        ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun _ _ =>
        ddhGdh_recvStep_ite (ddhGdh_recvStep_pure _ _ _ hSt0) <|
        ddhGdh_recvStep_bind0 (ddhGdh_primQ _) fun ss? _ => ?_
      cases ss? with
      | none => exact ddhGdh_recvStep_pure _ _ _ hSt0
      | some ss =>
        exact ddhGdh_fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry none ss none _ st st0 hFgEq hRtEq

private def fgEqPost {S : Setup} (st st' : FgAuthSimState S) : Prop :=
  st'.fgL = st.fgL ∧ st'.fgRootL = st.fgRootL

private def roRootStepPost {S : Setup} (st st' : FgAuthSimState S) : Prop :=
  a1g_rtRDone st' ≤ a1g_rtRDone st + 1 ∧ a1g_rtSDone st' = a1g_rtSDone st ∧ st'.fgL = st.fgL

private theorem ddhSign_liftSimStepRecv {S : Setup} {n : ℕ}
    {f : OracleComp GdhSimSpec (AuthResponse × FgAuthSimState S)}
    {st : FgAuthM5RecvSimState S} {P : FgAuthSimState S → Prop}
    (hf : IsQueryBoundP f a1g_isDdhGdh n ∧ ∀ p ∈ support f, P p.2) :
    IsQueryBoundP (do let (resp, sim') ← liftGdhToSign f; return (resp, { st with sim := sim' })) isDdhSign n ∧
    ∀ p ∈ support (do let (resp, sim') ← liftGdhToSign f; return (resp, { st with sim := sim' })), P p.2.sim := by
  refine ⟨(isQueryBoundP_bind (n := n) (m := 0) (ddhSign_lift hf.1) fun _ _ => ddhSign_pure _ 0).mono (by omega),
    fun p hp => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨⟨r, sim'⟩, hsim, rfl⟩
  exact hf.2 (r, sim') ((mem_support_liftGdhToSign_iff _ _).mp hsim)

private theorem ddhSign_lift1KeyRecv {S : Setup} {f : OracleComp GdhSignSimSpec (AuthResponse × FgAuth1KeySimState S)}
    {st : FgAuthM5RecvSimState S}
    (hf : IsQueryBoundP f isDdhSign 0 ∧ ∀ p ∈ support f, fgEqPost st.sim p.2.sim) :
    IsQueryBoundP (do let (resp, st1') ← f; return (resp, { st with sim := st1'.sim, sigBudget := st1'.sigBudget }))
      isDdhSign 0 ∧
    ∀ p ∈ support (do let (resp, st1') ← f; return (resp, { st with sim := st1'.sim, sigBudget := st1'.sigBudget })),
      fgEqPost st.sim p.2.sim := by
  refine ⟨ddhSign_bind0 hf.1 fun _ _ => ddhSign_pure _ 0, fun p hp => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨⟨r, st1⟩, hst1, rfl⟩; exact hf.2 (r, st1) hst1

private theorem ddhSign_fgAuthInitPrin1KeyGdh_local {S : Setup} (uIdx : ℕ) (U : Bytes)
    (u : Fin S.N_id) (st : FgAuth1KeySimState S) :
    IsQueryBoundP (fgAuthInitPrin1KeyGdh true uIdx U u st) isDdhSign 0 ∧
    ∀ p ∈ support (fgAuthInitPrin1KeyGdh true uIdx U u st), fgEqPost st.sim p.2.sim := by
  unfold fgAuthInitPrin1KeyGdh; split_ifs
  · exact ⟨ddhSign_pure _ 0,
        fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩⟩
  · refine ⟨ddhSign_bind0 (ddhSign_unif _) fun _ _ => ddhSign_bind0 (ddhSign_primQ _) fun _ _ => ddhSign_pure _ 0,
      fun p hp => by simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
                     rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩⟩

private theorem ddhSign_fgAuthGenSPK1KeyGdh_local (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv) (st : FgAuth1KeySimState S) :
    IsQueryBoundP (fgAuthGenSPK1KeyGdh true uIdx true uIdx bIdx S maxLen U V u j st) isDdhSign 0 ∧
    ∀ p ∈ support (fgAuthGenSPK1KeyGdh true uIdx true uIdx bIdx S maxLen U V u j st),
      fgEqPost st.sim p.2.sim := by
  unfold fgAuthGenSPK1KeyGdh
  have hPure : ∀ (r : AuthResponse) (st' : FgAuth1KeySimState S), st'.sim = st.sim →
      IsQueryBoundP (pure (r, st') : OracleComp GdhSignSimSpec _) isDdhSign 0 ∧
      ∀ p ∈ support (pure (r, st') : OracleComp GdhSignSimSpec _), fgEqPost st.sim p.2.sim := fun r st' h =>
    ⟨ddhSign_pure _ 0,
        fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨congrArg (·.fgL) h, congrArg (·.fgRootL) h⟩⟩
  split
  · split
    · exact hPure _ _ rfl
    · cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hPure _ _ rfl
      | some up =>
        rcases up with ⟨_, _⟩; dsimp only
        split
        · exact hPure _ _ rfl
        · refine ⟨ddhSign_bind0 (ddhSign_unif _) fun _ _ => ddhSign_bind0 (ddhSign_primQ _) fun _ _ =>
            ddhSign_bind0 (ddhSign_sigChalQ _) fun _ _ => ddhSign_bind0 (ddhSign_unif _) fun _ _ =>
            ddhSign_bind0 (ddhSign_primQ _) fun pqOut _ => by
              rcases pqOut with ⟨_, _⟩
              exact ddhSign_bind0 (ddhSign_sigChalQ _) fun _ _ => ddhSign_pure _ 0,
            fun p hp => by
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
              rcases hp with ⟨_, _, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · unfold _root_.Proofs.SignalPqxdh.Security.liftAuthSimStep1Key
    have hf : IsQueryBoundP (fgAuthStep true uIdx bIdx S maxLen U V (.genSPK u j) st.sim) a1g_isDdhGdh 0 ∧
        ∀ p ∈ support (fgAuthStep true uIdx bIdx S maxLen U V (.genSPK u j) st.sim), fgEqPost st.sim p.2 := by
      dsimp only [fgAuthStep]; split
      · exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
      · cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
        | some up =>
          rcases up with ⟨_, _⟩; dsimp only
          exact ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
            ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
            ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun pqOut _ => by
              rcases pqOut with ⟨_, _⟩
              exact ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
                ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
    refine ⟨ddhSign_bind0 (ddhSign_lift hf.1) fun _ _ => ddhSign_pure _ 0, fun p hp => ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨r, sim'⟩, hsim, rfl⟩
    exact hf.2 (r, sim') ((mem_support_liftGdhToSign_iff _ _).mp hsim)

private def isAuthRoQ {S : Setup} : AuthQuery S → Bool | .roQuery _ => true | _ => false
private def isAuthRootQ {S : Setup} : AuthQuery S → Bool | .roRootQuery _ _ => true | _ => false

private def onAuthGame {S : Setup} (pred : AuthQuery S → Bool) : (unifSpec + authSpec S).Domain → Prop
  | .inl _ => False | .inr q => pred q = true

private instance {S : Setup} (pred : AuthQuery S → Bool) : DecidablePred (onAuthGame pred)
  | .inl _ => isFalse False.elim | .inr q => inferInstanceAs (Decidable (pred q = true))

private theorem ddhSign_fgAuthM5RecvStepHalt_ro (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (secrets : Bytes) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V (.roQuery secrets) st)
      isDdhSign (4 * a1g_sDone st.sim) ∧
    ∀ p ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V (.roQuery secrets) st),
      a1g_RoStepPost st.sim p.2.sim := by
  unfold fgAuthM5RecvStepHalt; split_ifs
  · exact ddhSign_recvStep_pure _ _ _ ⟨Nat.le_succ _, rfl, rfl⟩
  · exact ddhSign_liftSimStepRecv (ddhGdh_fgRoQueryAuthGdh maxLen secrets st.sim)

private theorem ddhSign_fgAuthM5RecvStepHalt_root (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (rk dh : Bytes) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V (.roRootQuery rk dh) st)
      isDdhSign (a1g_rtSDone st.sim) ∧
    ∀ p ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V (.roRootQuery rk dh) st),
      roRootStepPost st.sim p.2.sim := by
  unfold fgAuthM5RecvStepHalt; split_ifs
  · exact ddhSign_recvStep_pure _ _ _ ⟨Nat.le_succ _, rfl, rfl⟩
  · exact ddhSign_liftSimStepRecv (ddhGdh_fgRoRootQueryAuthGdh maxLen rk dh st.sim)

private theorem ddhSign_fgAuthM5RecvStepHalt_sess (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (gq : AuthQuery S) (hS : isAuthSessionQ gq = true) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V gq st) isDdhSign
      (4 * (a1g_rDone st.sim + a1g_sDone st.sim) + (a1g_rtRDone st.sim + a1g_rtSDone st.sim)) ∧
    ∀ p ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V gq st),
      a1g_SessStepPost st.sim p.2.sim := by
  unfold fgAuthM5RecvStepHalt; split_ifs
  · exact ddhSign_recvStep_pure _ _ _ (a1g_sessStepPost_refl st.sim)
  · cases gq with
    | sendOPK u i bundle m0 m1 =>
      dsimp only [fgAuthM5RecvStep]; split_ifs
      · exact ddhSign_recvStep_pure _ _ _ (a1g_sessStepPost_refl st.sim)
      · exact ddhSign_lift_recv (ddhGdh_fgAuthM5RecvSendGdh S maxLen (.sendOPK u i) u bundle m0 m1 st)
    | sendNoOPK u i bundle m0 m1 =>
      dsimp only [fgAuthM5RecvStep]; split_ifs
      · exact ddhSign_recvStep_pure _ _ _ (a1g_sessStepPost_refl st.sim)
      · exact ddhSign_lift_recv (ddhGdh_fgAuthM5RecvSendGdh S maxLen (.sendNoOPK u i) u bundle m0 m1 st)
    | recvOPK k j o msg =>
      dsimp only [fgAuthM5RecvStep]
      exact ddhSign_lift_recv (ddhGdh_fgAuthM5RecvOPKGdh S maxLen k j o msg _ st.sim rfl rfl)
    | recvNoOPK k j l msg =>
      dsimp only [fgAuthM5RecvStep]
      exact ddhSign_lift_recv (ddhGdh_fgAuthM5RecvNoOPKGdh S maxLen k j l msg _ st.sim rfl rfl)
    | _ => cases hS

private theorem ddhSign_fgAuthM5RecvStepHalt_other (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (gq : AuthQuery S)
    (hRo : isAuthRoQ gq = false) (hRt : isAuthRootQ gq = false) (hS : isAuthSessionQ gq = false)
    (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V gq st) isDdhSign 0 ∧
    ∀ p ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V gq st), fgEqPost st.sim p.2.sim := by
  unfold fgAuthM5RecvStepHalt; split_ifs
  · exact ddhSign_recvStep_pure _ _ 0 ⟨rfl, rfl⟩
  · cases gq with
    | initPrin u =>
      exact ddhSign_lift1KeyRecv (ddhSign_fgAuthInitPrin1KeyGdh_local uIdx U u ⟨st.sim, st.sigBudget⟩)
    | genSPK u j =>
      exact ddhSign_lift1KeyRecv (ddhSign_fgAuthGenSPK1KeyGdh_local uIdx bIdx S maxLen U V u j ⟨st.sim, st.sigBudget⟩)
    | corruptIK u =>
      refine ddhSign_liftSimStepRecv ?_; dsimp only [fgAuthStep]
      cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) <;> exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
    | genOPK u j o =>
      refine ddhSign_liftSimStepRecv ?_; dsimp only [fgAuthStep]; split_ifs
      · exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
      · exact ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
    | revealDhSecrets => exact ddhSign_liftSimStepRecv (ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩)
    | registerKey sk =>
      refine ddhSign_liftSimStepRecv ?_; dsimp only [fgAuthStep]; split_ifs
      · exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
      · exact ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
    | roQuery _ => cases hRo
    | roRootQuery _ _ => cases hRt
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hS

private theorem ddhSign_runWithGdhSignStep_recv_phi (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) {α : Type} (mx : OracleComp (unifSpec + authSpec S) α) :
    ∀ (rR rtRR sR : ℕ) (st : FgAuthM5RecvSimState S),
      mx.IsQueryBoundP (onAuthGame isAuthRoQ) rR →
      mx.IsQueryBoundP (onAuthGame isAuthRootQ) rtRR →
      mx.IsQueryBoundP (onAuthGame isAuthSessionQ) sR →
      IsQueryBoundP (runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V) mx st)
        isDdhSign (a1g_authPhi st.sim rR rtRR sR) := by
  induction mx using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _ _ _; rw [runWithGdhSignStep_pure]; exact ddhSign_pure _ _
  | query_bind q k ih =>
    intro rR rtRR sR st hRo hRt hS
    rw [isQueryBoundP_query_bind_iff] at hRo hRt hS
    cases q with
    | inl n =>
      rw [runWithGdhSignStep_query_inl, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (fun hc => by cases hc), fun u => ih u rR rtRR sR st
        (by simpa [onAuthGame] using hRo.2 u) (by simpa [onAuthGame] using hRt.2 u)
        (by simpa [onAuthGame] using hS.2 u)⟩
    | inr gq =>
      rw [runWithGdhSignStep_query_inr]
      cases hRoQ : isAuthRoQ gq
      · cases hRtQ : isAuthRootQ gq
        · cases hSQ : isAuthSessionQ gq
          · have hs := ddhSign_fgAuthM5RecvStepHalt_other uIdx bIdx S maxLen U V gq hRoQ hRtQ hSQ st
            refine ddhSign_bind0 hs.1 fun p hp => ?_
            have ⟨hfg, hrt⟩ := hs.2 p hp
            simpa [a1g_authPhi, a1g_rDone, a1g_sDone, a1g_rtRDone, a1g_rtSDone, hfg, hrt] using
              ih p.1 rR rtRR sR p.2 (by simpa [onAuthGame, hRoQ] using hRo.2 p.1)
                (by simpa [onAuthGame, hRtQ] using hRt.2 p.1) (by simpa [onAuthGame, hSQ] using hS.2 p.1)
          · have hPos : 0 < sR := hS.1.resolve_left (by simp [onAuthGame, hSQ])
            obtain ⟨s', rfl⟩ : ∃ s', sR = s' + 1 := ⟨sR - 1, by omega⟩
            have hs := ddhSign_fgAuthM5RecvStepHalt_sess uIdx bIdx S maxLen U V gq hSQ st
            refine (isQueryBoundP_bind hs.1 fun p hp =>
              (ih p.1 rR rtRR s' p.2 (by simpa [onAuthGame, hRoQ] using hRo.2 p.1)
                (by simpa [onAuthGame, hRtQ] using hRt.2 p.1) (by simpa [onAuthGame, hSQ] using hS.2 p.1)).mono
                (by have h1 := a1g_phiMain_sess _ _ rR s' _ _ (hs.2 p hp).1
                    have h2 := a1g_phiRoot_sess _ _ rtRR s' _ _ (hs.2 p hp).2
                    unfold a1g_authPhi at *; omega :
                  a1g_authPhi p.2.sim rR rtRR s' ≤
                    a1g_authPhi st.sim rR rtRR (s' + 1) -
                      (4 * (a1g_rDone st.sim + a1g_sDone st.sim) + (a1g_rtRDone st.sim + a1g_rtSDone st.sim)))).mono ?_
            have h1 := a1g_phiMain_sess (a1g_rDone st.sim) (a1g_sDone st.sim) rR s' _ _ (Or.inl ⟨rfl, rfl⟩)
            have h2 := a1g_phiRoot_sess (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rtRR s' _ _ (Or.inl ⟨rfl, rfl⟩)
            unfold a1g_authPhi; omega
        · cases gq with
          | roRootQuery rk dh =>
            have hPos : 0 < rtRR := hRt.1.resolve_left (by simp [onAuthGame, isAuthRootQ])
            obtain ⟨rt', rfl⟩ : ∃ rt', rtRR = rt' + 1 := ⟨rtRR - 1, by omega⟩
            have hs := ddhSign_fgAuthM5RecvStepHalt_root uIdx bIdx S maxLen U V rk dh st
            refine (isQueryBoundP_bind hs.1 fun p hp =>
              (ih p.1 rR rt' sR p.2 (by simpa [onAuthGame, isAuthRoQ] using hRo.2 p.1)
                (by simpa [onAuthGame, isAuthRootQ] using hRt.2 p.1)
                (by simpa [onAuthGame, isAuthSessionQ] using hS.2 p.1)).mono
                (by have ⟨hrtL, hrtSE, hfgE⟩ := hs.2 p hp
                    unfold a1g_authPhi a1g_rDone a1g_sDone a1g_phiRoot; rw [hrtSE, hfgE]
                    have := Nat.mul_le_mul_right sR hrtL; omega :
                  a1g_authPhi p.2.sim rR rt' sR ≤
                    a1g_phiMain (a1g_rDone st.sim) (a1g_sDone st.sim) rR sR +
                      a1g_phiRoot (a1g_rtRDone st.sim + 1) (a1g_rtSDone st.sim) rt' sR)).mono ?_
            unfold a1g_authPhi
            have := a1g_phiRoot_ro (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rt' sR _ le_rfl; omega
          | _ => cases hRtQ
      · cases gq with
        | roQuery secrets =>
          have hPos : 0 < rR := hRo.1.resolve_left (by simp [onAuthGame, isAuthRoQ])
          obtain ⟨r', rfl⟩ : ∃ r', rR = r' + 1 := ⟨rR - 1, by omega⟩
          have hs := ddhSign_fgAuthM5RecvStepHalt_ro uIdx bIdx S maxLen U V secrets st
          refine (isQueryBoundP_bind hs.1 fun p hp =>
            (ih p.1 r' rtRR sR p.2 (by simpa [onAuthGame, isAuthRoQ] using hRo.2 p.1)
              (by simpa [onAuthGame, isAuthRootQ] using hRt.2 p.1)
              (by simpa [onAuthGame, isAuthSessionQ] using hS.2 p.1)).mono
              (by have ⟨hrL, hsE, hrtE⟩ := hs.2 p hp
                  unfold a1g_authPhi a1g_rtRDone a1g_rtSDone a1g_phiMain; rw [hsE, hrtE]
                  have := Nat.mul_le_mul_right sR (Nat.mul_le_mul_left 4 hrL); omega :
                a1g_authPhi p.2.sim r' rtRR sR ≤
                  a1g_phiMain (a1g_rDone st.sim + 1) (a1g_sDone st.sim) r' sR +
                    a1g_phiRoot (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rtRR sR)).mono ?_
          unfold a1g_authPhi
          have := a1g_phiMain_ro (a1g_rDone st.sim) (a1g_sDone st.sim) r' sR _ le_rfl; omega
        | _ => cases hRoQ

private theorem ddhGdh_extractCdhFromAuthM5Recv (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (extractCdhFromAuthM5Recv S maxLen U V st) a1g_isDdhGdh
      (maxLen + S.N_dh + S.N_sess_tot) := by
  unfold extractCdhFromAuthM5Recv
  refine ddhGdh_bind0 (ddhGdh_primQ _) fun powU _ => ?_
  cases (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == powU) with
  | some _ => exact (ddhGdh_primQ _).mono (Nat.zero_le _)
  | none =>
    have hLog : IsQueryBoundP (findMGdh (fun z => ddhGdhQ U V z)
        ((st.sim.advRoLog.take maxLen).map _root_.SignalPqxdh.Security.FgGapDh.extractDh1)) a1g_isDdhGdh maxLen :=
      (ddhGdh_findM_weight _ (fun _ => 1) (fun z => ddhGdh_ddhQ U V z) _).mono <| by
        rw [a1g_sum_map_const_eq, Nat.one_mul, List.length_map]; exact List.length_take_le _ _
    refine (isQueryBoundP_bind (m := S.N_dh + S.N_sess_tot) hLog fun m1 _ => ?_).mono (by omega)
    cases m1 with
    | some _ => exact ddhGdh_pure _ _
    | none =>
      refine ddhGdh_bind0 (ddhGdh_spkPows _) fun spkPows _ => ?_
      have hSend : IsQueryBoundP (findMapMGdh (initSendRecDh1CandWithPowsGdh st.sim.base.principals spkPows
          st.sim.advKeyPows) U V (st.sendRecs.take S.N_dh)) a1g_isDdhGdh S.N_dh :=
        (ddhGdh_findMapM_len _ (fun _ => ddhGdh_bind0 (ddhGdh_primQ _) fun _ _ => ddhGdh_primQ _) U V _).mono
          (List.length_take_le _ _)
      refine (isQueryBoundP_bind (m := S.N_sess_tot) hSend fun m2 _ => ?_).mono (by omega)
      cases m2 with
      | some _ => exact ddhGdh_pure _ _
      | none =>
        have hResp : IsQueryBoundP (findMapMGdh (respAuthDh1CandGdh S st.sim.base.spkBundles) U V
            (st.sim.respRecs.take S.N_sess_tot)) a1g_isDdhGdh S.N_sess_tot :=
          (ddhGdh_findMapM_len _ (fun _ => ddhGdh_primQ _) U V _).mono (List.length_take_le _ _)
        refine (isQueryBoundP_bind (m := 0) hResp fun m3 _ => by cases m3 <;> exact ddhGdh_pure _ 0).mono (by omega)

private theorem qb_min_of_imp {ι : Type} {spec : OracleSpec ι} {α : Type} {mx : OracleComp spec α}
    {p p₁ p₂ : spec.Domain → Prop} [DecidablePred p] [DecidablePred p₁] [DecidablePred p₂] {a b : ℕ}
    (h1 : mx.IsQueryBoundP p₁ a) (h2 : mx.IsQueryBoundP p₂ b)
    (imp1 : ∀ t, p t → p₁ t) (imp2 : ∀ t, p t → p₂ t) :
    mx.IsQueryBoundP p (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; exact isQueryBoundP_of_imp imp1 h1
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact isQueryBoundP_of_imp imp2 h2

private theorem isQueryBoundP_fgAuthM5RecvGapDhRunAt_ddh_bilinear (uIdx bIdx : ℕ)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    let M_ro := min b.q_ro b.q_total
    let M_root := min b.q_roRoot b.q_total
    let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
    IsQueryBoundP (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V) isDdhSign
      ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) + b.q_total + S.N_dh + S.N_sess_tot) := by
  intro M_ro M_root M_sess
  obtain ⟨hRoRaw, hSend, hRecv, hRootRaw, hTotRaw, hOnRaw⟩ := A.2
  have hRoM : A.1.run.IsQueryBoundP (onAuthGame isAuthRoQ) M_ro :=
    qb_min_of_imp hRoRaw hTotRaw
      (fun t ht => by rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onAuthGame, isAuthRoQ, isAuthRoQuery])
      (fun t ht => by rcases t with _ | _; exact ht.elim; rfl)
  have hRootM : A.1.run.IsQueryBoundP (onAuthGame isAuthRootQ) M_root :=
    qb_min_of_imp hRootRaw hTotRaw
      (fun t ht => by rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onAuthGame, isAuthRootQ, isAuthRoRootQuery])
      (fun t ht => by rcases t with _ | _; exact ht.elim; rfl)
  have hSessAll : A.1.run.IsQueryBoundP (onAuthGame isAuthSessionQ) S.N_sess_tot :=
    isQueryBoundP_or_add (p₁ := isAuthSendQuery) (p₂ := isAuthRecvQuery)
      (fun t ht => by rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onAuthGame, isAuthSessionQ, isAuthSendQuery, isAuthRecvQuery])
      hSend hRecv
  have hSessM : A.1.run.IsQueryBoundP (onAuthGame isAuthSessionQ) M_sess :=
    qb_min_of_imp
      (qb_min_of_imp hOnRaw hTotRaw
        (fun t ht => by rcases t with _ | gq; exact ht.elim; cases gq <;> simp_all [onAuthGame, isAuthSessionQ, isAuthOnlineQuery])
        (fun t ht => by rcases t with _ | _; exact ht.elim; rfl))
      hSessAll (fun _ h => h) (fun _ h => h)
  unfold fgAuthM5RecvGapDhRunAt
  refine ddhSign_bind0 (ddhSign_unif _) fun secb _ => ?_
  have hPhi := ddhSign_runWithGdhSignStep_recv_phi uIdx bIdx S b.q_total U V
    A.1.run M_ro M_root M_sess (FgAuthM5RecvSimState.empty S secb) hRoM hRootM hSessM
  have hPhiEmpty : a1g_authPhi (FgAuthM5RecvSimState.empty S secb).sim M_ro M_root M_sess =
      (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) := by
    change a1g_phiMain 0 0 M_ro M_sess + a1g_phiRoot 0 0 M_root M_sess = _
    unfold a1g_phiMain a1g_phiRoot; ring
  rw [hPhiEmpty] at hPhi
  exact (isQueryBoundP_bind (m := b.q_total + S.N_dh + S.N_sess_tot) hPhi fun p _ =>
    ddhSign_lift (ddhGdh_extractCdhFromAuthM5Recv S b.q_total U V p.2)).mono (by omega)

private instance :
    DecidablePred (fun q : (PrimBaseSpec + sigAndDdhOracle.spec).Domain => isDdhChalQuery q = true) :=
  fun q => inferInstanceAs (Decidable (isDdhChalQuery q = true))

private theorem isQueryBoundP_a1g2RecvKindProg_ddh (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) := by
  let M_ro := min b.q_ro b.q_total
  let M_root := min b.q_roRoot b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hLe : 5 * b.q_total ^ 2 ≤ (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)
  · refine (CostedReduction.queryBound_eval (a1g2RecvKindProg S b)
      (fun q => isDdhChalQuery q = true) authChalIfaceDdhQueryWeight samplerZeroQueryWeight ?_ ?_
      (fun _ => A.1.run) b.q_total (authAdv_gameBound S b A) (U, V)).mono ?_
    · intro g x hx; cases g with
      | inl _ => simp [isDdhChalQuery] at hx
      | inr t => cases t with
        | inl _ => simp [sigAndDdhOracle, isDdhChalQuery] at hx
        | inr u => rcases u with ⟨⟩; simp [authChalIfaceDdhQueryWeight]
    · intro n
      change IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhOracle.spec)
        (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (Sum.inl (Sum.inl n))))
        (fun q => isDdhChalQuery q = true) 0
      rw [isQueryBoundP_query_iff]; simp [isDdhChalQuery]
    · unfold authGdhQueryBudget; dsimp only
      change _ ≤ min (5 * b.q_total ^ 2) ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)) +
        b.q_total + S.N_dh + S.N_sess_tot
      rw [Nat.min_eq_left hLe]; exact a1g2RecvKindProg_totalDdhQueries_le S b
  · refine a1g2RecvKindProg_queryBound_of_forall_sampleAt S b A U V
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b)
      (fun _ => by simp [isDdhChalQuery]) fun uIdx bIdx =>
      (isQueryBoundP_fgAuthM5RecvGapDhRunAt_ddh_bilinear uIdx bIdx S b A U V).mono ?_
    unfold authGdhQueryBudget; dsimp only
    change (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) + b.q_total + S.N_dh + S.N_sess_tot ≤
      min (5 * b.q_total ^ 2) ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)) +
        b.q_total + S.N_dh + S.N_sess_tot
    rw [Nat.min_eq_right (Nat.le_of_not_le hLe)]

end BilinearDdh

/-! ## Two-class session-split primitive query bound for `fgAuthM5RecvGapDhRunAt` -/

section PrimSplit

private abbrev isPrimSign (q : GdhSignSimSpec.Domain) : Prop := isPrimQuery q = true
private abbrev isPrimGdh (q : GdhSimSpec.Domain) : Prop := isPrimQuery q = true

private theorem primGdh_pure {α : Type} (x : α) (n : ℕ) :
    IsQueryBoundP (pure x : OracleComp GdhSimSpec α) isPrimGdh n := isQueryBoundP_pure _ x n

private theorem primGdh_bind {α β : Type} {n₁ n₂ : ℕ}
    {mx : OracleComp GdhSimSpec α} {f : α → OracleComp GdhSimSpec β}
    (h1 : IsQueryBoundP mx isPrimGdh n₁) (h2 : ∀ x, IsQueryBoundP (f x) isPrimGdh n₂) :
    IsQueryBoundP (mx >>= f) isPrimGdh (n₁ + n₂) := isQueryBoundP_bind h1 fun x _ => h2 x

private theorem primGdh_ite_max {α : Type} {c : Bool} {n₁ n₂ : ℕ}
    {t e : OracleComp GdhSimSpec α}
    (ht : IsQueryBoundP t isPrimGdh n₁) (he : IsQueryBoundP e isPrimGdh n₂) :
    IsQueryBoundP (if c = true then t else e) isPrimGdh (max n₁ n₂) := by
  cases c; exact he.mono (le_max_right _ _); exact ht.mono (le_max_left _ _)

private theorem primGdh_unif {α : Type} (mx : OracleComp unifSpec α) :
    IsQueryBoundP (unifGdh mx) isPrimGdh 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact primGdh_pure a 0
  | query_bind n r ih =>
    change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))) >>=
      fun u => unifGdh (r u)) isPrimGdh 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [isPrimGdh, isPrimQuery]), fun u => (ih u).mono (Nat.zero_le _)⟩

private theorem primGdh_primQ (t : PrimQuery) : IsQueryBoundP (primGdhQ t) isPrimGdh 1 :=
  (isQueryBoundP_query_iff (spec := GdhSimSpec) isPrimGdh (Sum.inl (Sum.inr t)) 1).2 (fun _ => Nat.zero_lt_one)

private theorem primGdh_ddhQ (X Y Z : Bytes) : IsQueryBoundP (ddhGdhQ X Y Z) isPrimGdh 0 :=
  (isQueryBoundP_query_iff (spec := GdhSimSpec) isPrimGdh (Sum.inr (X, Y, Z)) 0).2
    (fun h => by simp [isPrimGdh, isPrimQuery] at h)

private theorem primGdh_embedPrim {α : Type} {n : ℕ} {mx : OracleComp PrimBaseSpec α}
    (h : PrimBounded mx n) :
    IsQueryBoundP (_root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := _root_.SignalPqxdh.gapDhOracleSpec) mx)
      isPrimGdh n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure a => exact primGdh_pure a n
  | query_bind t r ih =>
    unfold PrimBounded at h; rw [isQueryBoundP_query_bind_iff] at h
    cases t with
    | inl u =>
      change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl u))) >>=
        fun x => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := _root_.SignalPqxdh.gapDhOracleSpec) (r x))
        isPrimGdh n
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp [isPrimGdh, isPrimQuery]), fun x => ?_⟩
      have hx : PrimBounded (r x) n := by
        have hx0 := h.2 x
        change IsQueryBoundP (r x) (fun q => isPrimQuery₀ q = true) (if false = true then n - 1 else n) at hx0
        exact hx0
      simpa [isPrimGdh, isPrimQuery] using ih x hx
    | inr p =>
      have hn : 0 < n := h.1.resolve_left (by simp [isPrimQuery₀])
      change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inr p))) >>=
        fun x => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := _root_.SignalPqxdh.gapDhOracleSpec) (r x))
        isPrimGdh n
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr hn, fun x => ?_⟩
      have hx : PrimBounded (r x) (n - 1) := by
        have hx0 := h.2 x
        change IsQueryBoundP (r x) (fun q => isPrimQuery₀ q = true) (if true = true then n - 1 else n) at hx0
        exact hx0
      simpa [isPrimGdh, isPrimQuery] using ih x hx

private theorem primGdh_mkSecretPos (z : Bytes) : IsQueryBoundP (mkSecretPos z) isPrimGdh 1 := by
  unfold mkSecretPos; exact (primGdh_bind (primGdh_primQ _) fun _ => primGdh_pure _ 0).mono (by omega)

private theorem primGdh_twoSide (sk1 sk2 pk1 pk2 : Bytes) :
    IsQueryBoundP (computeTwoSideOrPairPos sk1 sk2 pk1 pk2) isPrimGdh 2 := by
  unfold computeTwoSideOrPairPos; split_ifs
  · exact (primGdh_bind (primGdh_primQ _) fun _ => primGdh_mkSecretPos _).mono (by omega)
  · exact (primGdh_bind (primGdh_primQ _) fun _ => primGdh_mkSecretPos _).mono (by omega)
  · unfold _root_.SignalPqxdh.Security.FgGapDh.mkPairPos
    exact (primGdh_bind (primGdh_primQ _) fun _ => primGdh_bind
        (primGdh_primQ _) fun _ => primGdh_pure _ 0).mono (by omega)

private theorem primGdh_optPos (sk1 pk1 : Bytes) (o : Option (Bytes × Bytes)) :
    IsQueryBoundP (computeOptPos sk1 pk1 o) isPrimGdh 2 := by
  unfold computeOptPos; cases o with
  | none => exact primGdh_pure _ 2
  | some p =>
    rcases p with ⟨_, _⟩; dsimp only
    rw [map_eq_bind_pure_comp]; exact (primGdh_bind (primGdh_twoSide _ _ _ _) fun _ => primGdh_pure _ 0).mono (by omega)

private theorem primGdh_findMGdh_zero {α : Type} (p : α → OracleComp GdhSimSpec Bool)
    (hp : ∀ x, IsQueryBoundP (p x) isPrimGdh 0) : ∀ xs : List α, IsQueryBoundP (findMGdh p xs) isPrimGdh 0
  | [] => primGdh_pure _ 0
  | x :: xs =>
    (primGdh_bind (hp x) fun b => by cases b; exact primGdh_findMGdh_zero p hp xs; exact primGdh_pure _ 0).mono (by omega)

private theorem primGdh_ddhEqGdh (a b : FgPoS) :
    IsQueryBoundP (_root_.SignalPqxdh.Security.FgGapDh.ddhEqGdh a b) isPrimGdh 0 := by
  unfold _root_.SignalPqxdh.Security.FgGapDh.ddhEqGdh
  cases a <;> cases b <;> dsimp only
  · exact primGdh_pure _ 0
  · split_ifs; exact primGdh_ddhQ _ _ _; exact primGdh_pure _ 0
  · split_ifs; exact primGdh_ddhQ _ _ _; exact primGdh_pure _ 0
  · exact primGdh_pure _ 0

private theorem primGdh_fgPatch (maxLen : ℕ) (p1 p2 p3 : FgPoS) (p4? : Option FgPoS) (ss : Bytes)
    (L : List FgPatchEntry) : IsQueryBoundP (fgPatch maxLen p1 p2 p3 p4? ss L) isPrimGdh 0 := by
  have hOpt : ∀ a b : Option FgPoS, IsQueryBoundP (_root_.SignalPqxdh.Security.FgGapDh.ddhEqOptGdh a b) isPrimGdh 0 := by
    intro a b; unfold _root_.SignalPqxdh.Security.FgGapDh.ddhEqOptGdh
    cases a <;> cases b <;> first | exact primGdh_pure _ 0 | exact primGdh_ddhEqGdh _ _
  have hM : ∀ e : FgPatchEntry, IsQueryBoundP (_root_.SignalPqxdh.Security.FgGapDh.fgEntryMatches p1 p2 p3 p4? ss e) isPrimGdh 0 := by
    intro e; unfold _root_.SignalPqxdh.Security.FgGapDh.fgEntryMatches; split_ifs
    · exact primGdh_pure _ 0
    · exact (primGdh_bind (primGdh_ddhEqGdh _ _) fun _ => primGdh_bind (primGdh_ddhEqGdh _ _) fun _ =>
        primGdh_bind (primGdh_ddhEqGdh _ _) fun _ => primGdh_bind (hOpt _ _) fun _ => primGdh_pure _ 0).mono (by omega)
  unfold fgPatch
  refine (primGdh_bind (n₂ := 0) (primGdh_findMGdh_zero _ hM _) fun m => ?_).mono (by omega)
  cases m with
  | some _ => exact primGdh_pure _ 0
  | none => exact (primGdh_bind (primGdh_unif _) fun _ => primGdh_pure _ 0).mono (by omega)

private theorem primGdh_fgRootPatch (maxLen : ℕ) (rk : Bytes) (p : FgPoS) (L : List FgRootEntry) :
    IsQueryBoundP (fgRootPatch maxLen rk p L) isPrimGdh 0 := by
  have hM : ∀ e : FgRootEntry, IsQueryBoundP (_root_.SignalPqxdh.Security.fgRootEntryMatches rk p e) isPrimGdh 0 := fun e => by
    unfold _root_.SignalPqxdh.Security.fgRootEntryMatches; split_ifs
    · exact primGdh_pure _ 0
    · exact primGdh_ddhEqGdh _ _
  unfold fgRootPatch
  refine (primGdh_bind (n₂ := 0) (primGdh_findMGdh_zero _ hM _) fun m => ?_).mono (by omega)
  cases m with
  | some _ => exact primGdh_pure _ 0
  | none =>
    exact (primGdh_bind (primGdh_unif _) fun _ => primGdh_bind
        (primGdh_unif _) fun _ => primGdh_pure _ 0).mono (by omega)

private theorem fgFindMPrim_eq {α : Type} (p : α → OracleComp PrimBaseSpec Bool) :
    ∀ xs : List α, _root_.SignalPqxdh.Security.FgGapDh.findMPrim p xs = _root_.SignalPqxdh.Security.findMPrim p xs
  | [] => rfl
  | x :: xs => by
    unfold _root_.SignalPqxdh.Security.FgGapDh.findMPrim _root_.SignalPqxdh.Security.findMPrim
    congr 1; funext b; cases b; exact fgFindMPrim_eq p xs; rfl

private theorem primBounded_fgFindMPrim_take {α : Type} (p : α → OracleComp PrimBaseSpec Bool)
    (c N : ℕ) (L : List α) (hp : ∀ x, PrimBounded (p x) c) :
    PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.findMPrim p (L.take N)) (N * c) := by
  rw [fgFindMPrim_eq]; exact primBounded_findMPrim_take p c N L hp

private theorem primBounded_fgAnyMPrim_take {α : Type} (p : α → OracleComp PrimBaseSpec Bool)
    (c N : ℕ) (L : List α) (hp : ∀ x, PrimBounded (p x) c) :
    PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.anyMPrim p (L.take N)) (N * c) := by
  have hAux : ∀ xs : List α, PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.anyMPrim p xs) (xs.length * c) := by
    intro xs; induction xs with
    | nil => exact primBounded_pure'
    | cons x xs ih =>
      unfold _root_.SignalPqxdh.Security.FgGapDh.anyMPrim
      exact primBounded_bind_le (xs.length * c) (hp x)
        (fun b => by cases b; exact ih; exact primBounded_pure') (by simp [Nat.succ_mul]; omega)
  exact (hAux (L.take N)).mono (Nat.mul_le_mul_right c (List.length_take_le N L))

private theorem primBounded_fgFindHonestPrincipalPrim (S : Setup)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim S principals ikB) (S.N_dh * 2) :=
  primBounded_fgFindMPrim_take _ 2 S.N_dh principals fun (_, _) =>
    primBounded_bind_le 1 (primBounded_primQ _)
      (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)) (by omega)

private theorem primBounded_fgResolveSigPkPrim (S : Setup)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.resolveSigPkPrim S principals ikB) (S.N_dh * 2) :=
  primBounded_bind_le 0 (primBounded_fgFindHonestPrincipalPrim S principals ikB)
    (fun r => by cases r <;> exact primBounded_pure') (by omega)

private theorem primBounded_fgKoskSenderOkPrim (S : Setup)
    (principals : List (Nat × PrincipalEntry)) (advKeyPows : List (Bytes × Bytes)) (ikAPk : Bytes) :
    PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.koskSenderOkPrim S principals advKeyPows ikAPk) (S.N_dh * 2 + 1) :=
  primBounded_bind_le 1 (primBounded_fgFindHonestPrincipalPrim S principals ikAPk)
    (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)) (by omega)

private theorem primBounded_fgKoskBundleOkPrim (S : Setup)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × _root_.SignalPqxdh.OpkEntry))
    (advKeyPows : List (Bytes × Bytes)) (bundle : _root_.SignalPqxdh.PreKeyBundleInput) :
    PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.koskBundleOkPrim S principals spkBundles
      opkEntries advKeyPows bundle) (6 * S.N_dh + 3) := by
  unfold _root_.SignalPqxdh.Security.FgGapDh.koskBundleOkPrim
    _root_.SignalPqxdh.Security.FgGapDh.isGameSpkPrim _root_.SignalPqxdh.Security.FgGapDh.isGameOpkPrim
  have h2 : ∀ {α : Type} {f : α → OracleComp PrimBaseSpec Bool},
      (∀ x, PrimBounded (f x) 2) → ∀ (L : List α), PrimBounded (_root_.SignalPqxdh.Security.FgGapDh.anyMPrim f
          (L.take S.N_dh)) (S.N_dh * 2) :=
    fun hf L => primBounded_fgAnyMPrim_take _ 2 S.N_dh L hf
  refine primBounded_bind_le (4 * S.N_dh + 3) (primBounded_fgFindHonestPrincipalPrim S principals bundle.ikB) (fun _ =>
    primBounded_bind_le (4 * S.N_dh + 2) (primBounded_primQ _) (fun _ =>
    primBounded_bind_le (2 * S.N_dh + 2) (h2 (fun (_, _) => primBounded_bind_le 1 (primBounded_primQ _)
      (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
          (by omega)) (by omega)) spkBundles) (fun _ =>
    primBounded_bind_le (2 * S.N_dh + 1) (primBounded_primQ _) (fun _ => ?_) (by omega)) (by omega)) (by omega)) (by omega)
  cases bundle.opkB? with
  | none => dsimp only; rw [pure_bind]; exact primBounded_pure'
  | some p =>
    rcases p with ⟨_, _⟩; dsimp only
    exact primBounded_bind_le 1 (h2 (fun (_, _) => primBounded_bind_le 1 (primBounded_primQ _)
      (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
          (by omega)) (by omega)) opkEntries)
      (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => by rw [pure_bind]; exact primBounded_pure')
          (by omega)) (by omega)

private theorem primBounded_lookupSpkSkPrim (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (advKeyPows : List (Bytes × Bytes)) (spkPk : Bytes) :
    PrimBounded (lookupSpkSkPrim S spkBundles advKeyPows spkPk) (S.N_dh + 1) := by
  unfold lookupSpkSkPrim
  refine primBounded_bind_le S.N_dh (primBounded_primQ _) (fun _ =>
    primBounded_bind_le 0 (primBounded_fgFindMPrim_take _ 1 S.N_dh spkBundles fun ⟨_, _⟩ =>
      primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega))
      (fun f => by cases f with | some _ => exact primBounded_pure' | none => cases advKeyPows.find? _ <;> exact primBounded_pure')
      (by omega)) (by omega)

private theorem primGdh_spkPows (xs : List ((Nat × Nat) × SpkBundleEntry)) :
    IsQueryBoundP (spkPowsGdh xs) isPrimGdh xs.length := by
  induction xs with
  | nil => exact primGdh_pure _ 0
  | cons x xs ih =>
    rcases x with ⟨_, _⟩; unfold spkPowsGdh
    exact (primGdh_bind (primGdh_primQ _) fun _ => primGdh_bind ih fun _ => primGdh_pure _ 0).mono (by simp; omega)

private theorem primGdh_findMapMGdh {α : Type} (f : α → OracleComp GdhSimSpec Bytes) (c : ℕ)
    (hf : ∀ x, IsQueryBoundP (f x) isPrimGdh c) (U V : Bytes) :
    ∀ xs : List α, IsQueryBoundP (findMapMGdh f U V xs) isPrimGdh (xs.length * c)
  | [] => by unfold findMapMGdh; exact primGdh_pure (none : Option Bytes) _
  | x :: xs => by
    unfold findMapMGdh
    refine (primGdh_bind (n₂ := 0 + xs.length * c) (hf x) fun cand =>
      primGdh_bind (n₂ := xs.length * c) (primGdh_ddhQ U V cand) fun ok => ?_).mono
      (by simp [Nat.succ_mul]; omega)
    cases ok
    · exact primGdh_findMapMGdh f c hf U V xs
    · exact (primGdh_pure _ 0).mono (Nat.zero_le _)

private theorem primSign_pure {α : Type} (x : α) (n : ℕ) :
    IsQueryBoundP (pure x : OracleComp GdhSignSimSpec α) isPrimSign n := isQueryBoundP_pure _ x n

private theorem primSign_bind {α β : Type} {n₁ n₂ : ℕ}
    {mx : OracleComp GdhSignSimSpec α} {f : α → OracleComp GdhSignSimSpec β}
    (h1 : IsQueryBoundP mx isPrimSign n₁) (h2 : ∀ x, IsQueryBoundP (f x) isPrimSign n₂) :
    IsQueryBoundP (mx >>= f) isPrimSign (n₁ + n₂) := isQueryBoundP_bind h1 fun x _ => h2 x

private theorem primSign_lift {α : Type} {n : ℕ} {mx : OracleComp GdhSimSpec α}
    (h : IsQueryBoundP mx isPrimGdh n) : IsQueryBoundP (liftGdhToSign mx) isPrimSign n :=
  isQueryBoundP_liftGdhToSign (fun bq => by cases bq <;> simp [isPrimSign, isPrimGdh, isPrimQuery])
    (fun _ => by simp [isPrimSign, isPrimGdh, isPrimQuery]) h

private theorem primSign_unif {α : Type} (mx : OracleComp unifSpec α) :
    IsQueryBoundP (unifGdhSign mx) isPrimSign 0 := primSign_lift (primGdh_unif mx)

private theorem primSign_primQ (t : PrimQuery) : IsQueryBoundP (primGdhSignQ t) isPrimSign 1 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) isPrimSign (Sum.inl (Sum.inr t)) 1).2 (fun _ => Nat.zero_lt_one)

private theorem primSign_sigChalQ (m : Bytes) : IsQueryBoundP (sigChalQ m) isPrimSign 0 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) isPrimSign (Sum.inr (Sum.inl (.sign m))) 0).2
    (fun h => by simp [isPrimSign, isPrimQuery] at h)

private theorem primGdh_ite_pure {α : Type} {c : Bool} {x : α} {e : OracleComp GdhSimSpec α} {n : ℕ}
    (h : c = false → IsQueryBoundP e isPrimGdh n) :
    IsQueryBoundP (if c = true then pure x else e) isPrimGdh n := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h rfl
  · simp only [↓reduceIte]; exact primGdh_pure x n

private theorem primGdh_ite {α : Type} {c : Bool} {e₁ e₂ : OracleComp GdhSimSpec α} {n : ℕ}
    (h₁ : c = true → IsQueryBoundP e₁ isPrimGdh n)
    (h₂ : c = false → IsQueryBoundP e₂ isPrimGdh n) :
    IsQueryBoundP (if c = true then e₁ else e₂) isPrimGdh n := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h₂ rfl
  · simp only [↓reduceIte]; exact h₁ rfl

private theorem primGdh_fgAuthM5RecvSendGdh (S : Setup) (maxLen : ℕ)
    (sid : _root_.SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bundle : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : Bytes) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 st) isPrimGdh
      (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  unfold fgAuthM5RecvSendGdh
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte]; exact primGdh_pure _ _
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : st.sim.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte]; exact primGdh_pure _ _
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact primGdh_pure _ _
  | some up =>
    rcases up with ⟨_, _⟩; dsimp only
    refine (primGdh_bind (n₂ := 78 * S.N_dh + 190) (primGdh_embedPrim
        (primBounded_fgFindHonestPrincipalPrim S _ _)) fun peerPrincipal? => ?_).mono (by omega)
    refine primGdh_ite_pure fun _ => ?_
    refine (primGdh_bind (n₂ := 70 * S.N_dh + 170) (primGdh_embedPrim
        (primBounded_fgKoskBundleOkPrim S _ _ _ _ _)) fun _ => ?_).mono (by omega)
    split; · exact primGdh_pure _ _
    refine (primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_unif _) fun _ =>
      primGdh_bind (primGdh_unif _) fun ephASk => primGdh_bind (primGdh_unif _) fun spqrCoins =>
      primGdh_bind (primGdh_embedPrim (primBounded_fgResolveSigPkPrim S _ _)) fun _ =>
      primGdh_bind (primGdh_primQ _) fun _ => primGdh_bind (n₂ := 68 * S.N_dh + 156) (primGdh_primQ _) fun _ => ?_).mono (by omega)
    split; · exact primGdh_pure _ _
    refine (primGdh_bind (n₂ := 68 * S.N_dh + 154) (primGdh_primQ _) fun kemOut => ?_).mono (by omega)
    cases kemOut with
    | none => exact primGdh_pure _ _
    | some km =>
      rcases km with ⟨ss, _⟩
      refine (primGdh_bind (primGdh_primQ _) fun _ => primGdh_bind (primGdh_primQ _) fun _ =>
        primGdh_bind (primGdh_embedPrim (primBounded_checkBundleProvenanceExactPrim_m5 S _ _ _ _)) fun ⟨_, _, _⟩ =>
        primGdh_bind (n₂ := 50 * S.N_dh + 130) (primGdh_embedPrim
            (primBounded_checkBundleSpkHonIdealPrim_m5 S _ _ _)) fun _ => ?_).mono (by omega)
      refine primGdh_ite (fun _ => ?_) (fun _ => ?_)
      · refine (primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_unif _) fun _ =>
          primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_unif _) fun _ =>
          primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (n₂ := 8) (primGdh_primQ _) fun spqrOut => ?_).mono (by omega)
        cases spqrOut with
        | none => exact primGdh_pure _ _
        | some sp =>
          rcases sp with ⟨_, _, _⟩; dsimp only
          refine (primGdh_bind (n₂ := 1) (primGdh_unif _) fun _ => primGdh_bind (n₂ := 0)
              (primGdh_primQ _) fun _ => ?_).mono (by omega)
          split_ifs <;> exact primGdh_pure _ 0
      · refine (primGdh_bind (n₂ := 30) (primGdh_embedPrim
            (primBounded_lookupSpkSkPrim S _ _ _)) fun _ => ?_).mono (by omega)
        refine (primGdh_bind (primGdh_twoSide _ _ _ _) fun pos1 =>
          primGdh_bind (primGdh_twoSide _ _ _ _) fun pos2 =>
          primGdh_bind (primGdh_twoSide _ _ _ _) fun pos3 =>
          primGdh_bind (primGdh_optPos _ _ _) fun pos4? =>
          primGdh_bind (n₂ := 16) (primGdh_fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL) fun ⟨drKey,
              _⟩ => ?_).mono (by omega)
        refine (primGdh_bind (n₂ := 12) (primGdh_primQ (.x25519 ephASk bundle.spkB)) fun dhRatchet =>
          primGdh_bind (n₂ := 11) (primGdh_mkSecretPos dhRatchet) fun posRatchet =>
          primGdh_bind (n₂ := 11) (primGdh_fgRootPatch maxLen drKey.rootKey posRatchet st.sim.fgRootL) fun ⟨⟨_, ck1_0⟩, _⟩ =>
          primGdh_bind (n₂ := 10) (primGdh_primQ (.chainKdfSeed ck1_0)) fun _ =>
          primGdh_bind (n₂ := 9) (primGdh_primQ (.chainKdfNext ck1_0)) fun _ =>
          primGdh_bind (n₂ := 8) (primGdh_primQ
              (.spqrInitSend drKey.pqrKey spqrCoins)) fun spqrOut => ?_).mono (by omega)
        cases spqrOut with
        | none => exact primGdh_pure _ _
        | some sp =>
          rcases sp with ⟨_, _, _⟩; dsimp only
          refine (primGdh_bind (n₂ := 1) (primGdh_primQ _) fun _ => primGdh_bind (n₂ := 0)
              (primGdh_primQ _) fun _ => ?_).mono (by omega)
          split_ifs <;> exact primGdh_pure _ 0

private theorem primGdh_fgAuthM5RecvFinishGdh (S : Setup) (maxLen : ℕ)
    (msg : _root_.SignalPqxdh.PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS) (updBase : AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry opkPk? ss pos4? updBase st)
      isPrimGdh (12 * S.N_sess_tot + 2 * S.N_dh + 40) := by
  have hSendLe : S.N_send_tot ≤ S.N_sess_tot := by unfold _root_.SignalPqxdh.Setup.N_sess_tot; omega
  unfold fgAuthM5RecvFinishGdh
  refine (primGdh_bind (n₂ := 2 * S.N_dh + 30) (primGdh_embedPrim
      (primBounded_fgFindMPrim_take _ 10 S.N_send_tot st.idealSessions
    fun s => primBounded_matchIdealAuthHandshakePrim_m5 _ _ _ _ _ s)) fun matched? => ?_).mono (by omega)
  cases matched? with
  | some _ =>
    refine (primGdh_bind (n₂ := 1 + (2 * S.N_dh + 3)) (primGdh_primQ _) fun _ =>
      primGdh_bind (n₂ := 2 * S.N_dh + 3) (primGdh_primQ _) fun _ => ?_).mono (by omega)
    split_ifs; · exact primGdh_pure _ _
    refine (primGdh_bind (n₂ := 2 * S.N_dh + 2) (primGdh_primQ _) fun spqr? => ?_).mono (by omega)
    cases spqr? with
    | none => exact primGdh_pure _ _
    | some sp =>
      rcases sp with ⟨_, _⟩; dsimp only
      split_ifs
      · refine (primGdh_bind (n₂ := 0) (primGdh_embedPrim
            (primBounded_fgFindHonestPrincipalPrim S _ _)) fun sp => ?_).mono (by omega)
        cases sp <;> exact primGdh_pure _ 0
      · exact primGdh_pure _ _
  | none =>
    refine (primGdh_bind (primGdh_twoSide _ _ _ _) fun pos1 =>
      primGdh_bind (primGdh_twoSide _ _ _ _) fun pos2 =>
      primGdh_bind (primGdh_twoSide _ _ _ _) fun pos3 =>
      primGdh_bind (primGdh_fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL) fun dkL =>
      primGdh_bind (primGdh_twoSide _ _ _ _) fun posR =>
      primGdh_bind (primGdh_fgRootPatch maxLen dkL.1.rootKey posR st.sim.fgRootL) fun _ =>
      primGdh_bind (n₂ := 10) (primGdh_embedPrim
          (primBounded_fgFindHonestPrincipalPrim S _ _)) fun senderP? => ?_).mono (by omega)
    dsimp only; split_ifs; · exact primGdh_pure _ _
    unfold fgAuthM5RecvFinishNonIdealGdh
    refine (primGdh_bind (primGdh_primQ _) fun _ => primGdh_bind (primGdh_primQ _) fun _ =>
      primGdh_bind (n₂ := 4) (primGdh_primQ _) fun spqr? => ?_).mono (by omega)
    cases spqr? with
    | none => exact primGdh_pure _ _
    | some sp =>
      rcases sp with ⟨_, _⟩; dsimp only
      refine (primGdh_bind (n₂ := 1) (primGdh_primQ _) fun _ => primGdh_bind (n₂ := 0)
          (primGdh_primQ _) fun pt? => ?_).mono (by omega)
      cases pt? with
      | none => exact primGdh_pure _ 0
      | some _ => cases senderP? <;> exact primGdh_pure _ 0

private theorem primGdh_fgAuthM5RecvOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvOPKGdh S maxLen k j o msg st) isPrimGdh
      (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  unfold fgAuthM5RecvOPKGdh
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte]; exact primGdh_pure _ _
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : st.sim.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · simp only [h2, ↓reduceIte]; exact primGdh_pure _ _
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  refine (primGdh_bind (n₂ := 12 * S.N_sess_tot + 2 * S.N_dh + 50)
    (primGdh_embedPrim (primBounded_fgKoskSenderOkPrim S _ _ _)) fun _ => ?_).mono (by omega)
  split_ifs; · exact primGdh_pure _ _
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact primGdh_pure _ _
  | some kp =>
    rcases kp with ⟨_, kEntry⟩; dsimp only
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => exact primGdh_pure _ _
    | some bp =>
      rcases bp with ⟨_, bEntry⟩; dsimp only
      cases st.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => exact primGdh_pure _ _
      | some op =>
        rcases op with ⟨_, oEntry⟩; dsimp only
        split_ifs; · exact primGdh_pure _ _
        refine (primGdh_bind (primGdh_primQ _) fun _ =>
          primGdh_bind (n₂ := 12 * S.N_sess_tot + 2 * S.N_dh + 46) (primGdh_primQ _) fun _ => ?_).mono (by omega)
        split_ifs; · exact primGdh_pure _ _
        refine (primGdh_bind (n₂ := 12 * S.N_sess_tot + 2 * S.N_dh + 44)
            (primGdh_primQ _) fun ss? => ?_).mono (by omega)
        cases ss? with
        | none => exact primGdh_pure _ _
        | some ss =>
          exact (primGdh_bind (primGdh_twoSide _ _ _ _) fun pos4 =>
            primGdh_fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry (some oEntry.opkPk) ss (some pos4) _ _).mono (by omega)

private theorem primGdh_fgAuthM5RecvNoOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvNoOPKGdh S maxLen k j l msg st) isPrimGdh
      (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  unfold fgAuthM5RecvNoOPKGdh
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte]; exact primGdh_pure _ _
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : st.sim.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · simp only [h2, ↓reduceIte]; exact primGdh_pure _ _
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  refine (primGdh_bind (n₂ := 12 * S.N_sess_tot + 2 * S.N_dh + 50)
    (primGdh_embedPrim (primBounded_fgKoskSenderOkPrim S _ _ _)) fun _ => ?_).mono (by omega)
  split_ifs; · exact primGdh_pure _ _
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact primGdh_pure _ _
  | some kp =>
    rcases kp with ⟨_, kEntry⟩
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => exact primGdh_pure _ _
    | some bp =>
      rcases bp with ⟨_, bEntry⟩
      refine (primGdh_bind (primGdh_primQ _) fun _ =>
        primGdh_bind (n₂ := 12 * S.N_sess_tot + 2 * S.N_dh + 46) (primGdh_primQ _) fun _ => ?_).mono (by omega)
      split_ifs; · exact primGdh_pure _ _
      refine (primGdh_bind (n₂ := 12 * S.N_sess_tot + 2 * S.N_dh + 44) (primGdh_primQ _) fun ss? => ?_).mono (by omega)
      cases ss? with
      | none => exact primGdh_pure _ _
      | some ss => exact (primGdh_fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry none ss none _ _).mono (by omega)

private theorem primSign_fgAuthM5RecvStepHalt_heavy (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (gq : AuthQuery S) (hS : isAuthSessionQ gq = true) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V gq st) isPrimSign
      (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  unfold fgAuthM5RecvStepHalt; split_ifs; · exact primSign_pure _ _
  cases gq with
  | sendOPK u i bundle m0 m1 =>
    dsimp only [fgAuthM5RecvStep]; split_ifs; · exact primSign_pure _ _
    exact primSign_lift (primGdh_fgAuthM5RecvSendGdh S maxLen (.sendOPK u i) u bundle m0 m1 st)
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only [fgAuthM5RecvStep]; split_ifs; · exact primSign_pure _ _
    exact primSign_lift (primGdh_fgAuthM5RecvSendGdh S maxLen (.sendNoOPK u i) u bundle m0 m1 st)
  | recvOPK k j o msg => exact primSign_lift (primGdh_fgAuthM5RecvOPKGdh S maxLen k j o msg _)
  | recvNoOPK k j l msg => exact primSign_lift (primGdh_fgAuthM5RecvNoOPKGdh S maxLen k j l msg _)
  | _ => cases hS

private theorem primSign_fgAuthM5RecvStepHalt_light (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (gq : AuthQuery S) (hNS : isAuthSessionQ gq = false) (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V gq st) isPrimSign 32 := by
  have lift32 : ∀ {α β : Type} {f : OracleComp GdhSimSpec α} {g : α → OracleComp GdhSignSimSpec β} {n : ℕ},
      IsQueryBoundP f isPrimGdh n → (∀ x, IsQueryBoundP (g x) isPrimSign 0) → n ≤ 32 →
      IsQueryBoundP (liftGdhToSign f >>= g) isPrimSign 32 := fun hf hg hle =>
    (primSign_bind (primSign_lift hf) hg).mono (by omega)
  unfold fgAuthM5RecvStepHalt; split_ifs; · exact primSign_pure _ _
  cases gq with
  | initPrin u =>
    dsimp only [fgAuthM5RecvStep]
    refine (primSign_bind (n₁ := 1) ?_ fun _ => primSign_pure _ 0).mono (by omega)
    unfold fgAuthInitPrin1KeyGdh; split; · exact primSign_pure _ 1
    exact (primSign_bind (primSign_unif _) fun _ => primSign_bind
        (primSign_primQ _) fun _ => primSign_pure _ 0).mono (by omega)
  | genSPK u j =>
    dsimp only [fgAuthM5RecvStep]
    refine (primSign_bind (n₁ := 32) ?_ fun _ => primSign_pure _ 0).mono (by omega)
    unfold fgAuthGenSPK1KeyGdh; split
    · split; · exact primSign_pure _ 32
      cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact primSign_pure _ 32
      | some up =>
        rcases up with ⟨_, _⟩; dsimp only
        split; · exact primSign_pure _ 32
        exact (primSign_bind (primSign_unif _) fun _ => primSign_bind (primSign_primQ _) fun _ =>
          primSign_bind (primSign_sigChalQ _) fun _ => primSign_bind (primSign_unif _) fun _ =>
          primSign_bind (primSign_primQ _) fun pqOut => by
            rcases pqOut with ⟨_, _⟩
            exact primSign_bind (primSign_sigChalQ _) fun _ => primSign_pure _ 0).mono (by omega)
    · unfold _root_.Proofs.SignalPqxdh.Security.liftAuthSimStep1Key
      refine lift32 (n := 4) ?_ (fun _ => primSign_pure _ 0) (by omega)
      dsimp only [fgAuthStep]; split; · exact primGdh_pure _ _
      cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact primGdh_pure _ _
      | some up =>
        rcases up with ⟨_, _⟩; dsimp only
        exact (primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_primQ _) fun _ =>
          primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_primQ _) fun _ =>
          primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_primQ _) fun pqOut => by
            rcases pqOut with ⟨_, _⟩
            exact primGdh_bind (primGdh_unif _) fun _ => primGdh_bind (primGdh_primQ _) fun _ => primGdh_pure _ 0).mono (by omega)
  | corruptIK u =>
    refine lift32 (n := 0) ?_ (fun _ => primSign_pure _ 0) (by omega)
    dsimp only [fgAuthStep]
    cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) <;> exact primGdh_pure _ 0
  | genOPK u j o =>
    refine lift32 (n := 1) ?_ (fun _ => primSign_pure _ 0) (by omega)
    dsimp only [fgAuthStep]; split_ifs; · exact primGdh_pure _ _
    exact (primGdh_bind (primGdh_unif _) fun _ => primGdh_bind
        (primGdh_primQ _) fun _ => primGdh_pure _ 0).mono (by omega)
  | roQuery secrets =>
    refine lift32 (n := 4) ?_ (fun _ => primSign_pure _ 0) (by omega)
    dsimp only [fgAuthStep, _root_.SignalPqxdh.Security.fgRoQueryAuthGdh]
    cases _root_.SignalPqxdh.Security.FgGapDh.parseRoSecrets secrets with
    | none =>
      cases st.sim.rawRoCache.find? (fun (s, _) => s == secrets) with
      | some _ => exact primGdh_pure _ _
      | none => exact (primGdh_bind (primGdh_unif _) fun _ => primGdh_pure _ 0).mono (by omega)
    | some parsed =>
      rcases parsed with ⟨dh1, dh2, dh3, dh4?, ss⟩
      refine (primGdh_bind (primGdh_mkSecretPos dh1) fun p1 =>
        primGdh_bind (primGdh_mkSecretPos dh2) fun p2 =>
        primGdh_bind (n₂ := 1) (primGdh_mkSecretPos dh3) fun p3 => ?_).mono (by omega)
      cases dh4? with
      | none =>
        dsimp only; rw [pure_bind]
        exact (primGdh_bind
            (primGdh_fgPatch maxLen p1 p2 p3 none ss st.sim.fgL) fun _ => primGdh_pure _ 0).mono (by omega)
      | some dh4 =>
        dsimp only; rw [map_eq_bind_pure_comp, bind_assoc]
        refine (primGdh_bind (n₂ := 0) (primGdh_mkSecretPos dh4) fun q4 => ?_).mono (by omega)
        simp only [Function.comp_apply, pure_bind]
        exact primGdh_bind (n₂ := 0) (primGdh_fgPatch maxLen p1 p2 p3 (some q4) ss st.sim.fgL) fun _ => primGdh_pure _ 0
  | roRootQuery rk dh =>
    refine lift32 (n := 1) ?_ (fun _ => primSign_pure _ 0) (by omega)
    dsimp only [fgAuthStep, _root_.SignalPqxdh.Security.fgRoRootQueryAuthGdh]
    exact (primGdh_bind (primGdh_mkSecretPos dh) fun pos =>
      primGdh_bind (primGdh_fgRootPatch maxLen rk pos st.sim.fgRootL) fun _ => primGdh_pure _ 0).mono (by omega)
  | revealDhSecrets => exact lift32 (n := 0) (primGdh_pure _ 0) (fun _ => primSign_pure _ 0) (by omega)
  | registerKey sk =>
    refine lift32 (n := 2) ?_ (fun _ => primSign_pure _ 0) (by omega)
    dsimp only [fgAuthStep]; split_ifs; · exact primGdh_pure _ _
    exact (primGdh_bind (primGdh_primQ _) fun _ => primGdh_bind
        (primGdh_primQ _) fun _ => primGdh_pure _ 0).mono (by omega)
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hNS

private theorem primGdh_extractCdhFromAuthM5Recv (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) :
    IsQueryBoundP (extractCdhFromAuthM5Recv S maxLen U V st) isPrimGdh
      (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  unfold extractCdhFromAuthM5Recv
  refine (primGdh_bind (n₂ := 3 * S.N_dh + S.N_sess_tot + 1) (primGdh_primQ _) fun powU => ?_).mono (by omega)
  cases (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == powU) with
  | some _ => exact (primGdh_primQ _).mono (by omega)
  | none =>
    refine (primGdh_bind (n₂ := 3 * S.N_dh + S.N_sess_tot + 1)
      (primGdh_findMGdh_zero _ (fun z => primGdh_ddhQ U V z) _) fun m1 => ?_).mono (by omega)
    cases m1 with
    | some _ => exact primGdh_pure _ _
    | none =>
      refine (primGdh_bind ((primGdh_spkPows _).mono (List.length_take_le S.N_dh _)) fun spkPows =>
        primGdh_bind (n₂ := S.N_sess_tot) ((primGdh_findMapMGdh _ 2 (fun rec => by
          unfold initSendRecDh1CandWithPowsGdh
          exact primGdh_bind (primGdh_primQ (.pow8 rec.2)) fun wSpk =>
            primGdh_primQ (.x25519 (_root_.SignalPqxdh.Security.lookupAuthSpkSkFromPows spkPows st.sim.advKeyPows wSpk)
              (_root_.SignalPqxdh.Security.lookupSenderIkPk st.sim.base.principals rec.1))) U V _).mono
          (by have := List.length_take_le S.N_dh st.sendRecs; omega : _ ≤ 2 * S.N_dh)) fun m2 => ?_).mono (by omega)
      cases m2 with
      | some _ => exact primGdh_pure _ _
      | none =>
        refine (primGdh_bind (n₂ := 0) ((primGdh_findMapMGdh _ 1 (fun _ => primGdh_primQ _) U V _).mono
          (by have := List.length_take_le S.N_sess_tot st.sim.respRecs; omega : _ ≤ S.N_sess_tot))
          fun m3 => by cases m3 <;> exact primGdh_pure _ 0).mono (by omega)

private theorem primSign_runWithGdhSignStep_twoClass {S : Setup} {α : Type}
    (step : (q : AuthQuery S) → FgAuthM5RecvSimState S →
      OracleComp GdhSignSimSpec ((authSpec S).Range q × FgAuthM5RecvSimState S))
    {kL kH : ℕ} (hk : kL ≤ kH)
    (hH : ∀ gq st, isAuthSessionQ gq = true → IsQueryBoundP (step gq st) isPrimSign kH)
    (hL : ∀ gq st, isAuthSessionQ gq = false → IsQueryBoundP (step gq st) isPrimSign kL)
    (mx : OracleComp (unifSpec + authSpec S) α) :
    ∀ {n m : ℕ},
      mx.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := authSpec S)) n →
      mx.IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthSessionQ t = true)) m →
      ∀ st, IsQueryBoundP (runWithGdhSignStep step mx st) isPrimSign (n * kL + min n m * (kH - kL)) := by
  induction mx using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; rw [runWithGdhSignStep_pure]; exact primSign_pure _ _
  | query_bind q k ih =>
    intro n m hn hm st; rw [isQueryBoundP_query_bind_iff] at hn hm
    cases q with
    | inl u =>
      rw [runWithGdhSignStep_query_inl, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp [isPrimSign, isPrimQuery]), fun x => ?_⟩
      simpa [isPrimSign, isPrimQuery] using ih x
        (by simpa [_root_.ReductionDsl.isGameQuery] using hn.2 x) (by simpa [onGame] using hm.2 x) st
    | inr gq =>
      rw [runWithGdhSignStep_query_inr]
      have hnPos : 0 < n := hn.1.resolve_left (by simp [_root_.ReductionDsl.isGameQuery])
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      cases hSess : isAuthSessionQ gq
      · refine (isQueryBoundP_bind (hL gq st hSess) fun p _ =>
          ih p.1 (by simpa [_root_.ReductionDsl.isGameQuery] using hn.2 p.1)
            (by simpa [onGame, hSess] using hm.2 p.1) p.2).mono ?_
        have hmul := Nat.mul_le_mul_right (kH - kL) (by omega : min n' m ≤ min (n' + 1) m)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hmPos : 0 < m := hm.1.resolve_left (by simp [onGame, hSess])
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine (isQueryBoundP_bind (hH gq st hSess) fun p _ =>
          ih p.1 (by simpa [_root_.ReductionDsl.isGameQuery] using hn.2 p.1)
            (by simpa [onGame, hSess] using hm.2 p.1) p.2).mono ?_
        rw [show min (n' + 1) (m' + 1) = min n' m' + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
        omega

private theorem isQueryBoundP_fgAuthM5RecvGapDhRunAt_prim (uIdx bIdx : ℕ)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V) isPrimSign (gdhPrimQueryBudget S b) := by
  let kL : ℕ := 32
  let kH : ℕ := 16 * (5 * S.N_dh + S.N_sess_tot + 12)
  have hk : kL ≤ kH := by dsimp only [kL, kH]; omega
  unfold fgAuthM5RecvGapDhRunAt
  refine (primSign_bind (primSign_unif _) fun secb =>
    primSign_bind (primSign_runWithGdhSignStep_twoClass
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) hk
      (fun gq st hS => primSign_fgAuthM5RecvStepHalt_heavy uIdx bIdx S b.q_total U V gq hS st)
      (fun gq st hNS => primSign_fgAuthM5RecvStepHalt_light uIdx bIdx S b.q_total U V gq hNS st)
      A.1.run (authAdv_gameBound S b A ()) (authAdv_sessionBound_on S b A)
      (FgAuthM5RecvSimState.empty S secb))
      fun p => primSign_lift (primGdh_extractCdhFromAuthM5Recv S b.q_total U V p.2)).mono ?_
  rw [← a1g_split_prim_eq_gdhPrimQueryBudget S b]
  set q := b.q_total; set k := min q (min b.q_on S.N_sess_tot); set X := 5 * S.N_dh + S.N_sess_tot + 12
  have hkLe : k ≤ q := min_le_left _ _
  obtain ⟨r, hr⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  have h1 : kH - kL = d := by dsimp only [kL, kH, X]; omega
  have h2 : q - k = r := by omega
  have h3 : 16 * (k + 1) * X = (k + 1) * (32 + d) := by rw [← hd]; ring
  rw [h1, h2, h3, hd]; dsimp only [kL]; rw [hr]; nlinarith

private theorem isQueryBoundP_a1g2RecvKindProg_prim (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  a1g2RecvKindProg_queryBound_of_forall_sampleAt S b A U V
    (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) (fun _ => by simp [isPrimQuery])
    fun uIdx bIdx => isQueryBoundP_fgAuthM5RecvGapDhRunAt_prim uIdx bIdx S b A U V

end PrimSplit

/-- Semantic query compliance `(a1g2RecvKindDslAdv S b A).Bounded`. -/
theorem a1g2RecvKindDslAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (a1g2RecvKindDslAdv S b A).Bounded :=
  ⟨fun U V => isQueryBoundP_a1g2RecvKindProg_ddh S b A U V,
   fun U V => a1g2RecvKindProg_sig_bounded S b A U V,
   fun U V => isQueryBoundP_a1g2RecvKindProg_prim S b A U V⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvBound
