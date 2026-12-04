/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `Auth.ck` `CompCapsOK` Certificates & Query/Response Wire Bounds (`AuthCkSimBase4`, `#17`)

Untrusted proof module (`std3` axioms only). Discharges `CompCapsOK` across all phases of
`prfCk1KeyKindProgH` (`ck_prog_caps_ok`), decomposes `AuthQuery` bit-lengths into `ValCk`
(`authQ_valCk`), and bounds `AuthResponse` wire bit-lengths (`rdec_encode_len_of_bound`,
`ck_rdec_encode_len_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedTy mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ
  genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roFixedShadowArmC
  roRootFixedShadowArmC syncFixedShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (ckBaseArmC
  ckRebuildE liftAuthPrim1 prfCk1KeyKindProgH prfCkKindFinishC prfCkKindHandleC prfCkKindInitC shA)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1 clampPhase1
  needsClamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen EnvCkShp LN ParamAuthSide TyCk
  ValCk ValCkShift baseCkBot ckM0 ckM0_bounds tyCkBot tyCkLeB tyCkNormSt tyCkStepStB
  valCkShift_of_leB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK CompCapsOKGen ExprCapsOK
  compCapsList compCapsOK_of_capsList evalCompCk evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (CkStTy FhstTy PrfRoTy RSFTy RecvInTy
  SendInTy ckBundleShp ckHdrShp ckQShp ckRecvPreLegC ckRecvQShp ckRespBoundOf ckRespShp
  ckSendPreLegC ckSendQShp ckStShp compCapsOK_rename evalCompCk_rename optAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a (CkArmStepCert ck_handle_per_arm_ok
  ck_handle_tight_per_arm_ok evalCompCk_caseSum_eq)

noncomputable section CapsAndWireBounds

set_option linter.unusedSimpArgs false

/-! ## §3. `CompCapsOK` Certificates Across `init`, `handle`, and `finish` -/

private def ListLe (M : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => x ≤ M ∧ ListLe M xs

private theorem mem_le_of_listLe {M : ℕ} : ∀ (l : List ℕ), ListLe M l → ∀ x ∈ l, x ≤ M
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | _ :: xs, ⟨hy, hxs⟩, x, hx =>
      match List.mem_cons.mp hx with
      | .inl rfl => hy
      | .inr hx' => mem_le_of_listLe xs hxs x hx'

private theorem caps_init_rfl (S : Setup) (q : ℕ) :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkInitDslK S q)) =
      some ([min q S.N_sess_tot], []) := by kernel_rfl

private abbrev dhCap (S : Setup) (K : ℕ) : ℕ := min K S.N_dh

private theorem caps_fin_rfl (S : Setup) (K : ℕ) :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkFinishDsl S K)) =
      some ([dhCap S K, dhCap S K, dhCap S K, dhCap S K,
        4 * dhCap S K, 4 * dhCap S K, 4 * dhCap S K, 4 * dhCap S K, 4 * dhCap S K,
        K, K, K, K, K, K, K], []) := by
  kernel_rfl

private theorem caps_b1_rfl (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy .nat])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       initPrin1KeyFixedKB F fhst u)) = some ([F.K_on], []) := by kernel_rfl

private theorem caps_b2_rfl (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy .nat])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       corruptFixedKB F fhst u)) = some ([F.K_on, F.K_on], []) := by kernel_rfl

private theorem caps_b3_rfl (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy (.prod .nat .nat)])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genSpkFixedKB F fhst x)) = some ([F.K_on, F.K_on], []) := by kernel_rfl

private theorem caps_b4_rfl (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod FhstTy (.prod .nat (.prod .nat .nat))])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genOpkFixedKB F fhst x)) = some ([F.K_on], []) := by kernel_rfl

private theorem caps_b12_rfl :
    compCapsList (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod FhstTy (_root_.SignalPqxdh.LegacyCosted.B 32)])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun sk =>
       registerFixedKB fhst sk)) = some ([], []) := by kernel_rfl

private theorem caps_send_t_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim (ckSendPreLegC S F true)) =
      some ([F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, F.K_on,
        dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
        dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        F.K_ro, F.K_ro, dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on], []) := by
  kernel_rfl

private theorem caps_send_f_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim (ckSendPreLegC S F false)) =
      some ([F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, F.K_on,
        dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
        dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        F.K_ro, F.K_ro, dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on], []) := by
  kernel_rfl

private theorem caps_recv_t_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim (ckRecvPreLegC S F true)) =
      some ([F.K_on, dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
        dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, F.K_ro, F.K_ro, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on], []) := by
  kernel_rfl

private theorem caps_recv_f_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsList (mapComp tlAuthPrim (ckRecvPreLegC S F false)) =
      some ([F.K_on, dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
        dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, F.K_ro, F.K_ro, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
        dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on], []) := by
  kernel_rfl

private theorem caps_sync_rfl (S : Setup) (a : Ty pqAtomicSig) (cap : ℕ) :
    compCapsList (syncFixedShadowRespC (I := pqAuthPrimIface) cap
      (Γ := [embedTy RSFTy, a, PrfRoTy, (authCodec S).Q]) .v0 (.snd .v2)) =
      some ([1, avlHeightCap cap, avlHeightCap cap, 1, avlHeightCap cap, avlHeightCap cap],
        [avlHeightCap cap, avlHeightCap cap]) := by kernel_rfl

private theorem caps_ro1_rfl (S : Setup) (cap : ℕ) :
    compCapsList (roFixedShadowArmC aiAuthPrim cap (Γ := [PB 192, PrfRoTy, (authCodec S).Q])
      (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0) =
      some ([avlHeightCap cap, avlHeightCap cap], [avlHeightCap cap]) := by kernel_rfl

private theorem caps_ro2_rfl (S : Setup) (cap : ℕ) :
    compCapsList (roRootFixedShadowArmC aiAuthPrim cap
      (Γ := [.prod (PB 32) (PB 32), PrfRoTy, (authCodec S).Q])
      (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0) =
      some ([avlHeightCap cap, avlHeightCap cap], [avlHeightCap cap]) := by kernel_rfl

private theorem caps_dispatchAuthQ {M0 H : ℕ} {S : Setup} {out : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps pqAuthPrimIface [.nat, CkStTy, (authCodec S).Q] out}
    {a2 : Comp pqAtomicOps pqAuthPrimIface [.nat, CkStTy, (authCodec S).Q] out}
    {a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, CkStTy, (authCodec S).Q] out}
    {a4 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), CkStTy, (authCodec S).Q] out}
    {a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CkStTy, (authCodec S).Q] out}
    {a6 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CkStTy, (authCodec S).Q] out}
    {a7 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, CkStTy, (authCodec S).Q] out}
    {a8 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, CkStTy, (authCodec S).Q] out}
    {a9 : Comp pqAtomicOps pqAuthPrimIface [PB 192, CkStTy, (authCodec S).Q] out}
    {a10 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), CkStTy, (authCodec S).Q] out}
    {a11 : Comp pqAtomicOps pqAuthPrimIface [.unit, CkStTy, (authCodec S).Q] out}
    {a12 : Comp pqAtomicOps pqAuthPrimIface [PB 32, CkStTy, (authCodec S).Q] out}
    (c1 : CompCapsOK M0 H a1) (c2 : CompCapsOK M0 H a2) (c3 : CompCapsOK M0 H a3)
    (c4 : CompCapsOK M0 H a4) (c5 : CompCapsOK M0 H a5) (c6 : CompCapsOK M0 H a6)
    (c7 : CompCapsOK M0 H a7) (c8 : CompCapsOK M0 H a8) (c9 : CompCapsOK M0 H a9)
    (c10 : CompCapsOK M0 H a10) (c11 : CompCapsOK M0 H a11) (c12 : CompCapsOK M0 H a12) :
    CompCapsOK M0 H (dispatchAuthQ (I := pqAuthPrimIface) (Γ := [CkStTy, (authCodec S).Q])
      (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) := by
  simp only [dispatchAuthQ, Expr.v0, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename, true_and]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩

private theorem caps_shadowArm {M0 H : ℕ} {S : Setup} {a σR r : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: [(authCodec S).Q]) (.prod r σR)}
    (h : CompCapsOK M0 H arm) :
    CompCapsOK M0 H (shadowArmC (sh := shA) arm) := by
  simp only [shadowArmC, Expr.v0, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename, true_and, and_true]
  exact h

private theorem caps_sendArm {M0 H : ℕ} {S : Setup} {F : AuthKindFuels}
    {c : Comp pqxdhOps pqPrimIface [SendInTy]
      (.prod RSFTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)}
    (h1 : CompCapsOK M0 H (mapComp tlAuthPrim c))
    (h2 : CompCapsOK M0 H (syncFixedShadowRespC (I := pqAuthPrimIface) F.K_cap
      (Γ := [embedTy RSFTy, authSendQAtomicTy, PrfRoTy, (authCodec S).Q]) .v0 (.snd .v2))) :
    CompCapsOK M0 H (shadowBind2C (t := embedTy RSFTy) (Γ := [(authCodec S).Q])
      (liftAuthPrim1 c (.pair (.pair (.fst .v1) .v0) .v2))
      (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) := by
  simp only [shadowBind2C, liftAuthPrim1, ckRebuildE, Expr.v0, Expr.v1, Expr.v2,
    CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename, true_and, and_true]
  exact ⟨h1, h2⟩

private theorem caps_recvArm {M0 H : ℕ} {S : Setup} {F : AuthKindFuels}
    {c : Comp pqxdhOps pqPrimIface [RecvInTy]
      (.prod RSFTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)}
    (h1 : CompCapsOK M0 H (mapComp tlAuthPrim c))
    (h2 : CompCapsOK M0 H (syncFixedShadowRespC (I := pqAuthPrimIface) F.K_cap
      (Γ := [embedTy RSFTy, authRecvQAtomicTy, PrfRoTy, (authCodec S).Q]) .v0 (.snd .v2))) :
    CompCapsOK M0 H (shadowBind2C (t := embedTy RSFTy) (Γ := [(authCodec S).Q])
      (liftAuthPrim1 c (.pair (.pair (.fst .v1) .v0) .v2))
      (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) := by
  simp only [shadowBind2C, liftAuthPrim1, ckRebuildE, Expr.v0, Expr.v1, Expr.v2,
    CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename, true_and, and_true]
  exact ⟨h1, h2⟩

private theorem caps_ckBaseArm {M0 H : ℕ} {S : Setup} (arg : Ty pqSig)
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSFTy}
    (h : CompCapsOK M0 H (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy arg])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step fhst x))) :
    CompCapsOK M0 H (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (ckBaseArmC S step)) := by
  simp only [shadowArmC, ckBaseArmC, liftAuthPrim1, ckRebuildE, Expr.v0, Expr.v1, Expr.v2,
    CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename, true_and, and_true]
  exact h

private theorem caps_emptyAvl_rfl :
    compCapsList (Comp.ret (I := pqAuthPrimIface)
      (Γ := [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy),
        .prod (PB 32) (PB 32)])
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoBothAvlE) =
      some ([], []) := by kernel_rfl

private theorem caps_anone_rfl (S : Setup) :
    compCapsList (Comp.ret (I := pqAuthPrimIface) (Γ := [.unit, PrfRoTy, (authCodec S).Q])
      (.pair aNoneAtomicE .v1)) = some ([], []) := by kernel_rfl

private theorem caps_clampInit {M0 H : ℕ} {σ : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit σ)}
    (hc : CompCapsOK M0 H c) :
    CompCapsOK M0 H (clampPhase1 c) := by
  simp only [clampPhase1, needsClamp, clampFixedE, Bool.or_self, ↓reduceIte,
    CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename]
  exact ⟨⟨True.intro, True.intro⟩, hc⟩

private theorem ck_handle_caps_ok {S : Setup} {M0 : ℕ} (F : AuthKindFuels)
    (h32 : 4294967296 ≤ M0) (hKon : F.K_on ≤ M0) (hKro : F.K_ro ≤ M0)
    (hHM0 : avlHeightCap F.K_cap ≤ M0) (hDh : dhCap S F.K_on ≤ M0) :
    CompCapsOK M0 (avlHeightCap F.K_cap) (prfCkKindHandleC S F) := by
  let H := avlHeightCap F.K_cap
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  have hSyncSh : ∀ (a : Ty pqAtomicSig), CompCapsOK M0 H
      (syncFixedShadowRespC (I := pqAuthPrimIface) F.K_cap
        (Γ := [embedTy RSFTy, a, PrfRoTy, (authCodec S).Q]) .v0 (.snd .v2)) := fun a =>
    compCapsOK_of_capsList h32 _ (caps_sync_rfl S a F.K_cap)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRo1 : CompCapsOK M0 H
      (roFixedShadowArmC aiAuthPrim F.K_cap (Γ := [PB 192, PrfRoTy, (authCodec S).Q])
        (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0) :=
    compCapsOK_of_capsList h32 _ (caps_ro1_rfl S F.K_cap)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRo2 : CompCapsOK M0 H
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (Γ := [.prod (PB 32) (PB 32), PrfRoTy, (authCodec S).Q])
        (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0) :=
    compCapsOK_of_capsList h32 _ (caps_ro2_rfl S F.K_cap)
      (by intro x hx; simp at hx; subst hx; exact hHM0)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hRebuildRo : ∀ {a : Ty pqAtomicSig}, CompCapsOK M0 H
      (Comp.ret (I := pqAuthPrimIface)
        (Γ := [.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authFixedShadowStTy,
          a, PrfRoTy, (authCodec S).Q])
        (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) := fun {a} => by
    simp only [ckRebuildE, CompCapsOK, CompCapsOKGen, ExprCapsOK, Expr.v0, Expr.v2, and_self]
  have hANone : CompCapsOK M0 H
      (Comp.ret (I := pqAuthPrimIface) (Γ := [.unit, PrfRoTy, (authCodec S).Q])
        (.pair aNoneAtomicE .v1)) :=
    compCapsOK_of_capsList h32 _ (caps_anone_rfl S)
      (fun _ hx => False.elim (List.not_mem_nil hx)) hNil
  have hSendT : ListLe M0 [F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
      F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
      dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      F.K_ro, F.K_ro, dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on] :=
    ⟨hKon, hKon, hDh, hDh, hKon, hDh, hKon, hDh, hKon, hDh, hDh, hDh, hKon, hDh, hKon, hKon,
      hDh, hDh, hDh, hKro, hKro, hDh, hKon, hKon, hDh, hDh, hDh, True.intro⟩
  have hRecvT : ListLe M0 [F.K_on, dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, F.K_ro, F.K_ro, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on] :=
    ⟨hKon, hDh, hKon, hKon, hKon, hKon, hKon, hDh, hDh, hKon, hDh, hDh, hDh, hDh, hKon, hDh,
      hDh, hDh, hDh, hKon, hDh, hDh, hDh, hDh, hKon, hDh, hDh, hDh, hDh, hKon, hDh, hDh, hDh,
      hDh, hKon, hDh, hDh, hDh, hDh, hKro, hKro, hKon, hDh, hDh, hDh, hDh, hKon, hDh, hDh, hDh,
      hDh, True.intro⟩
  have hRecvF : ListLe M0 [F.K_on, dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, F.K_ro, F.K_ro, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
      dhCap S F.K_on] :=
    ⟨hKon, hDh, hKon, hKon, hKon, hKon, hDh, hDh, hKon, hDh, hDh, hDh, hDh, hKon, hDh,
      hDh, hDh, hDh, hKon, hDh, hDh, hDh, hDh, hKon, hDh, hDh, hDh, hDh, hKon, hDh, hDh, hDh,
      hDh, hKon, hDh, hDh, hDh, hDh, hKro, hKro, hKon, hDh, hDh, hDh, hDh, hKon, hDh, hDh, hDh,
      hDh, True.intro⟩
  exact caps_dispatchAuthQ
    (caps_ckBaseArm .nat (compCapsOK_of_capsList h32 _ (caps_b1_rfl F)
      (mem_le_of_listLe _ ⟨hKon, True.intro⟩) hNil))
    (caps_ckBaseArm .nat (compCapsOK_of_capsList h32 _ (caps_b2_rfl F)
      (mem_le_of_listLe _ ⟨hKon, hKon, True.intro⟩) hNil))
    (caps_ckBaseArm (.prod .nat .nat) (compCapsOK_of_capsList h32 _ (caps_b3_rfl F)
      (mem_le_of_listLe _ ⟨hKon, hKon, True.intro⟩) hNil))
    (caps_ckBaseArm (.prod .nat (.prod .nat .nat)) (compCapsOK_of_capsList h32 _ (caps_b4_rfl F)
      (mem_le_of_listLe _ ⟨hKon, True.intro⟩) hNil))
    (caps_sendArm (compCapsOK_of_capsList h32 (mapComp tlAuthPrim (ckSendPreLegC S F true))
      (caps_send_t_rfl S F) (mem_le_of_listLe _ hSendT) hNil) (hSyncSh authSendQAtomicTy))
    (caps_sendArm (compCapsOK_of_capsList h32 (mapComp tlAuthPrim (ckSendPreLegC S F false))
      (caps_send_f_rfl S F) (mem_le_of_listLe _ hSendT) hNil) (hSyncSh authSendQAtomicTy))
    (caps_recvArm (compCapsOK_of_capsList h32 (mapComp tlAuthPrim (ckRecvPreLegC S F true))
      (caps_recv_t_rfl S F) (mem_le_of_listLe _ hRecvT) hNil) (hSyncSh authRecvQAtomicTy))
    (caps_recvArm (compCapsOK_of_capsList h32 (mapComp tlAuthPrim (ckRecvPreLegC S F false))
      (caps_recv_f_rfl S F) (mem_le_of_listLe _ hRecvF) hNil) (hSyncSh authRecvQAtomicTy))
    (caps_shadowArm ⟨hRo1, hRebuildRo⟩)
    (caps_shadowArm ⟨hRo2, hRebuildRo⟩)
    (caps_shadowArm hANone)
    (caps_ckBaseArm (_root_.SignalPqxdh.LegacyCosted.B 32)
      (compCapsOK_of_capsList h32 _ caps_b12_rfl
        (fun _ hx => False.elim (List.not_mem_nil hx)) hNil))

private theorem ck_finish_caps_ok {S : Setup} {M0 H : ℕ} (F : AuthKindFuels)
    (h32 : 4294967296 ≤ M0) (hKon : F.K_on ≤ M0)
    (hDh : dhCap S F.K_on ≤ M0) (hDh4 : 4 * dhCap S F.K_on ≤ M0) :
    CompCapsOK M0 H (shadowFstC (sh := shA) (prfCkKindFinishC S F)) := by
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  simp only [shadowFstC, prfCkKindFinishC, CompCapsOK, CompCapsOKGen, ExprCapsOK, compCapsOK_rename, Expr.v0,
    true_and, and_true]
  exact compCapsOK_of_capsList h32 _ (caps_fin_rfl S F.K_on)
    (mem_le_of_listLe _ ⟨hDh, hDh, hDh, hDh, hDh4, hDh4, hDh4, hDh4, hDh4,
      hKon, hKon, hKon, hKon, hKon, hKon, hKon, True.intro⟩) hNil

-- Discharges `CompCapsOK` across all 12 handler arms and init/finish of `prfCk1KeyKindProgH`.
theorem ck_prog_caps_ok {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : ParamAuthSide S b w n) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    CompCapsOK (ckM0 b) H (prfCk1KeyKindProgH S b).init ∧
    CompCapsOK (ckM0 b) H (clampIn1 (prfCk1KeyKindProgH S b)).init ∧
    CompCapsOK (ckM0 b) H (prfCk1KeyKindProgH S b).handle ∧
    CompCapsOK (ckM0 b) H (prfCk1KeyKindProgH S b).finish := by
  intro H
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, hHM0, hSess, hDh, hDh4⟩ := ckM0_bounds hs
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  have hEmptyAvl : CompCapsOK (ckM0 b) H
      (.ret (I := pqAuthPrimIface)
        (Γ := [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy),
          .prod (PB 32) (PB 32)])
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoBothAvlE) :=
    compCapsOK_of_capsList h32 _ caps_emptyAvl_rfl
      (fun _ hx => False.elim (List.not_mem_nil hx)) hNil
  have hInitBase : CompCapsOK (ckM0 b) H (prfCk1KeyKindProgH S b).init := by
    simp only [prfCk1KeyKindProgH, shadowInitC, prfCkKindInitC,
      CompCapsOK, CompCapsOKGen, ExprCapsOK, Expr.v0, true_and, and_true]
    exact ⟨compCapsOK_of_capsList h32 _ (caps_init_rfl S b.q_total)
      (mem_le_of_listLe _ ⟨hSess, True.intro⟩) hNil, hEmptyAvl⟩
  exact ⟨hInitBase, caps_clampInit hInitBase,
    ck_handle_caps_ok (AuthKindFuels.ofBudget S b) h32 hKon hKro hHM0 hDh,
    ck_finish_caps_ok (AuthKindFuels.ofBudget S b) h32 hKon hDh hDh4⟩

/-! ## §4. Query Encoding `ValCk` Decomposition & Response Wire-Length Bound -/

theorem authQ_valCk {S : Setup} {b : QueryBudget} {w n q_cap Mst : ℕ} (hs : ParamAuthSide S b w n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    ∃ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ q_cap / 9 ∧
      ValCk L1 L2 L3 L4 (ckM0 b) Mst H (q_cap / 9) (authCodec S).Q (ckQShp S) ((authCodec S).qenc t) := by
  intro H
  obtain ⟨_, hId, hRecv, hOpk, hNoOpk, hSOpk, hSNoOpk, _⟩ := ckM0_bounds hs
  have finOk : ∀ {N : ℕ} (u : Fin N), N ≤ ckM0 b →
      ValCk 0 0 0 0 (ckM0 b) Mst H (q_cap / 9) .nat LN.lit0 u.val := fun u hN => by
    change u.val ≤ (LN.lit0).eval (ckM0 b) Mst H (q_cap / 9) + 0
    have := u.isLt; dsimp only [LN.lit0, LN.eval]; omega
  have henc : (BitCodec.encode t).length ≤ q_cap := ht
  cases t with
  | initPrin u => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId⟩
  | corruptIK u => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId⟩
  | genSPK u j => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId, finOk j hRecv⟩
  | genOPK u j o => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId, finOk j hRecv, finOk o hOpk⟩
  | sendOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendOPK u i bu m0 m1) =
          BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      have hbu : BitCodec.encode bu = BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++
          BitCodec.encode bu.spkB ++ BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++
          BitCodec.encode bu.pqspkId ++ BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
      rw [hq, hbu] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB
      have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkB
      have := bytes_encode_length bu.pqspkSig; have := bytes_encode_length m0
      have := bytes_encode_length m1
      have hopk : match bu.opkB? with | none => True | some (_, ob) => ob.length ≤ q_cap / 9 := by
        rcases hop : bu.opkB? with _ | ⟨oid, ob⟩; · trivial
        have ho : BitCodec.encode (some (oid, ob)) = true :: (BitCodec.encode oid ++ BitCodec.encode ob) := rfl
        rw [hop, ho] at henc; simp only [List.length_cons, List.length_append] at henc
        have := bytes_encode_length ob; omega
      refine ⟨bu.ikB.length, bu.spkB.length, m0.length, m1.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, ReductionDsl.bundleV, ckQShp, ckSendQShp,
        ckBundleShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk i hSOpk, ⟨?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
      · simp [BLen.eval]
      · simp [BLen.eval]
      · simp [BLen.eval]; omega
      · rcases hop : bu.opkB? with _ | ⟨_, ob⟩; · trivial
        · rw [hop] at hopk; dsimp only at hopk
          dsimp only [ReductionDsl.PU32, PB, ValCkShift, ValCk, BLen.eval]
          exact ⟨rfl, by omega⟩
      · simp [BLen.eval]; omega
      · simp [BLen.eval]; omega
      · simp [BLen.eval]
      · simp [BLen.eval]
  | sendNoOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendNoOPK u i bu m0 m1) =
          BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      have hbu : BitCodec.encode bu = BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++
          BitCodec.encode bu.spkB ++ BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++
          BitCodec.encode bu.pqspkId ++ BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
      rw [hq, hbu] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB
      have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkB
      have := bytes_encode_length bu.pqspkSig; have := bytes_encode_length m0
      have := bytes_encode_length m1
      have hopk : match bu.opkB? with | none => True | some (_, ob) => ob.length ≤ q_cap / 9 := by
        rcases hop : bu.opkB? with _ | ⟨oid, ob⟩; · trivial
        have ho : BitCodec.encode (some (oid, ob)) = true :: (BitCodec.encode oid ++ BitCodec.encode ob) := rfl
        rw [hop, ho] at henc; simp only [List.length_cons, List.length_append] at henc
        have := bytes_encode_length ob; omega
      refine ⟨bu.ikB.length, bu.spkB.length, m0.length, m1.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, ReductionDsl.bundleV, ckQShp, ckSendQShp,
        ckBundleShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk i hSNoOpk, ⟨?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
      · simp [BLen.eval]
      · simp [BLen.eval]
      · simp [BLen.eval]; omega
      · rcases hop : bu.opkB? with _ | ⟨_, ob⟩; · trivial
        · rw [hop] at hopk; dsimp only at hopk
          dsimp only [ReductionDsl.PU32, PB, ValCkShift, ValCk, BLen.eval]
          exact ⟨rfl, by omega⟩
      · simp [BLen.eval]; omega
      · simp [BLen.eval]; omega
      · simp [BLen.eval]
      · simp [BLen.eval]
  | recvOPK u j o msg =>
      have hq : BitCodec.encode (AuthQuery.recvOPK u j o msg) =
          BitCodec.encode (6 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
            BitCodec.encode o ++ (BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length msg.hdr.ikAPk; have := bytes_encode_length msg.hdr.ekAPk
      have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.ephAPk
      have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
      refine ⟨msg.hdr.ikAPk.length, msg.ephAPk.length, msg.pqRatchetMsg.length, msg.aeadCt.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, SignalPqxdh.Costed.preKeyMsgV,
        ReductionDsl.hdrV, ckQShp, ckRecvQShp, ckHdrShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk j hRecv, finOk o hOpk,
        ⟨by simp [BLen.eval], by simp [BLen.eval]; omega, rfl,
          by rcases msg.hdr.opkId? with _ | _ <;> [trivial; rfl], rfl, by simp [BLen.eval]; omega⟩,
        by simp [BLen.eval], by simp [BLen.eval], by simp [BLen.eval]⟩
  | recvNoOPK u j l msg =>
      have hq : BitCodec.encode (AuthQuery.recvNoOPK u j l msg) =
          BitCodec.encode (7 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
            BitCodec.encode l ++ (BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length msg.hdr.ikAPk; have := bytes_encode_length msg.hdr.ekAPk
      have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.ephAPk
      have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
      refine ⟨msg.hdr.ikAPk.length, msg.ephAPk.length, msg.pqRatchetMsg.length, msg.aeadCt.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, SignalPqxdh.Costed.preKeyMsgV,
        ReductionDsl.hdrV, ckQShp, ckRecvQShp, ckHdrShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk j hRecv, finOk l hNoOpk,
        ⟨by simp [BLen.eval], by simp [BLen.eval]; omega, rfl,
          by rcases msg.hdr.opkId? with _ | _ <;> [trivial; rfl], rfl, by simp [BLen.eval]; omega⟩,
        by simp [BLen.eval], by simp [BLen.eval], by simp [BLen.eval]⟩
  | roQuery sec =>
      have hq : BitCodec.encode (AuthQuery.roQuery (S := S) sec) =
          BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec := rfl
      rw [hq, List.length_append, bytes_encode_length] at henc
      exact ⟨sec.length, 0, 0, 0, by omega,
        by simp [authCodec, SignalPqxdh.Costed.authQenc, ckQShp, ValCk, ValCkShift, BLen.eval]⟩
  | roRootQuery rk dh =>
      have hq : BitCodec.encode (AuthQuery.roRootQuery (S := S) rk dh) =
          BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh := rfl
      rw [hq, List.length_append, List.length_append, bytes_encode_length, bytes_encode_length] at henc
      exact ⟨rk.length, dh.length, 0, 0, by omega,
        by simp [authCodec, SignalPqxdh.Costed.authQenc, ckQShp, ValCk, ValCkShift, BLen.eval]⟩
  | revealDhSecrets => exact ⟨0, 0, 0, 0, Nat.zero_le _, trivial⟩
  | registerKey sk =>
      have hq : BitCodec.encode (AuthQuery.registerKey (S := S) sk) =
          BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk := rfl
      rw [hq, List.length_append, bytes_encode_length] at henc
      exact ⟨sk.length, 0, 0, 0, by omega,
        by simp [authCodec, SignalPqxdh.Costed.authQenc, ckQShp, ValCk, ValCkShift, BLen.eval]⟩

@[expose] def ckRespBoundOf3 (B_sm B_lg B_ro : ℕ) : TyCk authRT :=
  ((), ((.const B_sm, .const B_sm), (.const B_sm, ((.const B_sm, .const B_sm),
    (tyCkBot (.const B_sm) LN.stBase _,
      ((tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg))),
        ((tyCkBot (.const B_sm) LN.stBase _,
          (.const B_sm, (.const B_sm,
            (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg)))))),
          ((), ((tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_sm, .const B_lg))),
            (tyCkBot (.const B_ro) LN.stBase _,
              ((.const B_ro, .const B_ro), tyCkBot (.const B_sm) LN.stBase _)))))))))))

abbrev ckRespRoBound : TyCk authRT := ckRespBoundOf3 0 0 32

theorem ckRespRoBound_norm : tyCkNormSt authRT ckRespRoBound = ckRespRoBound := by kernel_rfl
theorem ckRespRoBound_stepSt :
    tyCkStepStB authRT ckRespRoBound (tyCkNormSt authRT ckRespRoBound) = true := by kernel_rfl

private theorem cert_ro1_roB (S : Setup) (F : AuthKindFuels) :
    optAll (fun o => tyCkLeB authRT o.1 ckRespRoBound)
      (evalCompCk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))) = true := by kernel_rfl

private theorem cert_ro2_roB (S : Setup) (F : AuthKindFuels) :
    optAll (fun o => tyCkLeB authRT o.1 ckRespRoBound)
      (evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))) = true := by kernel_rfl

theorem ck_ro_arms_roBound (S : Setup) (F : AuthKindFuels) :
    (∃ o, evalCompCk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true) ∧
    (∃ o, evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
            (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true) := by
  have h1 := cert_ro1_roB S F
  have h2 := cert_ro2_roB S F
  constructor
  · rcases he1 : evalCompCk 932068 false false _ _ with _ | o1
    · rw [he1] at h1; nomatch h1
    · rw [he1] at h1; exact ⟨o1, rfl, h1⟩
  · rcases he2 : evalCompCk 932068 false false _ _ with _ | o2
    · rw [he2] at h2; nomatch h2
    · rw [he2] at h2; exact ⟨o2, rfl, h2⟩

theorem ckRespShp_bound : tyCkLeB authRT ckRespShp (ckRespBoundOf 30000 932068) = true := by kernel_rfl

private theorem tagLen_le_12 (k : ℕ) (hk : k ≤ 11) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

private theorem rdec_len_v4 {S : Setup} (q : AuthQuery S)
    {v4 : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy).denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ}
    (hb : ValCk 0 0 0 0 M0 Mst H Lq _ (tyCkBot (.const B_sm) LN.stBase _) v4) :
    (BitCodec.encode ((authCodec S).rdec q (.inr (.inr (.inr (.inr (.inl v4))))))).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases v4 with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
  dsimp only [ValCk, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
  have ht := tagLen_le_12 4 (by decide)
  have := bytes_encode_length ik; have := bytes_encode_length spk
  have := bytes_encode_length ssig; have := bytes_encode_length pqpk
  have := bytes_encode_length pqsig
  have hop : (BitCodec.encode (ReductionDsl.bundleOfV (ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig)).opkB?).length ≤
      9 * B_sm + 200 := by
    rcases opk? with _ | ⟨oid, ob⟩
    · change [false].length ≤ _; simp
    · have hob : ob.length ≤ B_sm := by
        have h0 := hb.2.2.2.2.1.2
        dsimp only [ValCkShift, BLen.const, BLen.eval] at h0; omega
      have := bytes_encode_length ob
      change (true :: (BitCodec.encode oid ++ BitCodec.encode ob)).length ≤ _
      simp only [List.length_cons, List.length_append, u32Len]; omega
  change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
    BitCodec.encode spk ++ BitCodec.encode ssig ++
    BitCodec.encode (ReductionDsl.bundleOfV (ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig)).opkB? ++
    BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
  simp only [List.length_append, u32Len]; omega

private theorem rdec_len_v5 {S : Setup} (q : AuthQuery S)
    {v5 : (_root_.SignalPqxdh.Costed.preKeyMsgT).denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ}
    (hb : ValCk 0 0 0 0 M0 Mst H Lq _ (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg))) v5) :
    (BitCodec.encode ((authCodec S).rdec q (.inr (.inr (.inr (.inr (.inr (.inl v5)))))))).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases v5 with ⟨⟨ik, ek, sid, oid?, pqid, kct⟩, eph, pqm, act⟩
  dsimp only [ValCk, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
  have ht := tagLen_le_12 5 (by decide)
  have := bytes_encode_length ik; have := bytes_encode_length ek
  have := bytes_encode_length kct; have := bytes_encode_length eph
  have := bytes_encode_length pqm; have := bytes_encode_length act
  have ho : (BitCodec.encode oid?).length ≤ 33 := by
    rcases oid? with _ | oid; · decide
    · change (true :: BitCodec.encode oid).length ≤ _; simp [u32Len]
  change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
    BitCodec.encode sid ++ BitCodec.encode oid? ++ BitCodec.encode pqid ++
    BitCodec.encode kct ++ BitCodec.encode eph ++ BitCodec.encode pqm ++
    BitCodec.encode act)).length ≤ _
  simp only [List.length_append, u32Len]; omega

private theorem rdec_len_v6 {S : Setup} (q : AuthQuery S)
    {v6 : (Ty.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))
      (.prod (PB 32) (.prod (PB 32) _root_.SignalPqxdh.Costed.preKeyMsgT))).denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ}
    (hb : ValCk 0 0 0 0 M0 Mst H Lq _
      (tyCkBot (.const B_sm) LN.stBase _,
        (.const B_sm, (.const B_sm,
          (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg)))))) v6) :
    (BitCodec.encode ((authCodec S).rdec q (.inr (.inr (.inr (.inr (.inr (.inr (.inl v6))))))))).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases v6 with ⟨⟨dk1, dk2, dk3⟩, a1, a2, ⟨ik, ek, sid, oid?, pqid, kct⟩, eph, pqm, act⟩
  dsimp only [ValCk, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
  have ht := tagLen_le_12 6 (by decide)
  have := bytes_encode_length dk1; have := bytes_encode_length dk2; have := bytes_encode_length dk3
  have := bytes_encode_length a1; have := bytes_encode_length a2
  have := bytes_encode_length ik; have := bytes_encode_length ek
  have := bytes_encode_length kct; have := bytes_encode_length eph
  have := bytes_encode_length pqm; have := bytes_encode_length act
  have ho : (BitCodec.encode oid?).length ≤ 33 := by
    rcases oid? with _ | oid; · decide
    · change (true :: BitCodec.encode oid).length ≤ _; simp [u32Len]
  change (BitCodec.encode (6 : ℕ) ++
    (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
    BitCodec.encode a1 ++ BitCodec.encode a2 ++
    ((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++
      BitCodec.encode oid? ++ BitCodec.encode pqid ++ BitCodec.encode kct) ++
      BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act)).length ≤ _
  simp only [List.length_append, u32Len]; omega

-- Discharges parameterized response bit-encoding length across all 12 `AuthResponse` constructors.
theorem rdec_encode_len_of_bound3 {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hb : ValCk 0 0 0 0 M0 Mst H Lq authRT (ckRespBoundOf3 B_sm B_lg B_ro) r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | v4 | v5 | v6 | u7 | v8 | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | dh
  · have ht := tagLen_le_12 0 (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 1 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 2 (by decide)
    have := bytes_encode_length pk
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 3 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · exact rdec_len_v4 q hb
  · exact rdec_len_v5 q hb
  · exact rdec_len_v6 q hb
  · have ht := tagLen_le_12 7 (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · rcases v8 with ⟨⟨dk1, dk2, dk3⟩, a1, a2, pt⟩
    dsimp only [ValCk, ckRespBoundOf3, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 8 (by decide)
    have := bytes_encode_length dk1; have := bytes_encode_length dk2; have := bytes_encode_length dk3
    have := bytes_encode_length a1; have := bytes_encode_length a2; have := bytes_encode_length pt
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
      BitCodec.encode a1 ++ BitCodec.encode a2 ++ BitCodec.encode pt).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 9 (by decide)
    have := bytes_encode_length d1; have := bytes_encode_length d2; have := bytes_encode_length d3
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 10 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · exact hno.elim

theorem rdec_encode_len_of_bound {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {B_sm B_lg M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hb : ValCk 0 0 0 0 M0 Mst H Lq authRT (ckRespBoundOf B_sm B_lg) r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 81 * B_sm + 18 * B_lg + 2000 := by
  have h0 := rdec_encode_len_of_bound3 (B_sm := B_sm) (B_lg := B_lg) (B_ro := B_sm) q hno hb
  omega

theorem ck_ro_rdec_encode_len_le {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hb : ValCk 0 0 0 0 M0 Mst H Lq authRT ckRespRoBound r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 3000 :=
  le_trans (rdec_encode_len_of_bound3 q hno hb) (by decide)

theorem ck_rdec_encode_len_le {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hr : ValCk 0 0 0 0 M0 Mst H Lq authRT ckRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 20000000 :=
  le_trans (rdec_encode_len_of_bound3 q hno (valCkShift_of_leB authRT ckRespShp _ ckRespShp_bound hr))
    (by decide)

/-! ## §5. Polymorphic `dispatchAuthQ` Evaluator Closure (`loose` & `tight`) -/

private theorem isSome_caseSum {cap : ℕ} {tg : Bool} {Γ : List (Ty pqAtomicSig)}
    {a b out : Ty pqAtomicSig} {sh : EnvCkShp Γ}
    {e : Expr pqAtomicOps Γ (.sum a b)} {sa : TyCk a} {sb : TyCk b}
    {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) out}
    {r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) out}
    (he : evalExprCk false false sh e = some (sa, sb))
    (hl : (evalCompCk cap tg false (.cons sa sh) l).isSome = true)
    (hr : (evalCompCk cap tg false (.cons sb sh) r).isSome = true) :
    (evalCompCk cap tg false sh (.caseSum e l r)).isSome = true := by
  rw [evalCompCk_caseSum_eq, he]
  cases h1 : evalCompCk cap tg false (.cons sa sh) l with
  | none => rw [h1] at hl; nomatch hl
  | some _ =>
    cases h2 : evalCompCk cap tg false (.cons sb sh) r with
    | none => rw [h2] at hr; nomatch hr
    | some _ => dsimp only; rw [h1, h2]; rfl

private theorem isSome_wk {cap : ℕ} {tg : Bool} {Γ Δ : List (Ty pqAtomicSig)}
    {a out : Ty pqAtomicSig} {sa : TyCk a} {shΓ : EnvCkShp Γ} {shΔ : EnvCkShp Δ}
    {ξ : ∀ {x}, Var Γ x → Var Δ x}
    {c : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) out}
    (hc : (evalCompCk cap tg false (.cons sa shΓ) c).isSome = true)
    (hξ : ∀ {x} (v : Var Γ x), shΔ.get (ξ v) = shΓ.get v) :
    (evalCompCk cap tg false (.cons sa shΔ)
      (compRename (fun {t} (v : Var (a :: Γ) t) =>
        match v with | .zero => .zero | .succ v' => .succ (ξ v')) c)).isSome = true := by
  rwa [evalCompCk_rename c _ (.cons sa shΓ) (.cons sa shΔ)
    (fun v => by cases v with | zero => rfl | succ v' => exact hξ v')]

theorem evalCompCk_dispatchAuthQ_isSome {cap : ℕ} {tg : Bool} {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (sh : EnvCkShp Γ) (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {s1 s2 : TyCk .nat} {s3 : TyCk (.prod .nat .nat)} {s4 : TyCk (.prod .nat (.prod .nat .nat))}
    {s5 s6 : TyCk authSendQAtomicTy} {s7 s8 : TyCk authRecvQAtomicTy}
    {s9 : TyCk (PB 192)} {s10 : TyCk (.prod (PB 32) (PB 32))} {s11 : TyCk .unit} {s12 : TyCk (PB 32)}
    (hq : evalExprCk false false sh qE =
      some (s1, (s2, (s3, (s4, (s5, (s6, (s7, (s8, (s9, (s10, (s11, s12))))))))))))
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out)
    (h1 : (evalCompCk cap tg false (.cons s1 sh) a1).isSome = true)
    (h2 : (evalCompCk cap tg false (.cons s2 sh) a2).isSome = true)
    (h3 : (evalCompCk cap tg false (.cons s3 sh) a3).isSome = true)
    (h4 : (evalCompCk cap tg false (.cons s4 sh) a4).isSome = true)
    (h5 : (evalCompCk cap tg false (.cons s5 sh) a5).isSome = true)
    (h6 : (evalCompCk cap tg false (.cons s6 sh) a6).isSome = true)
    (h7 : (evalCompCk cap tg false (.cons s7 sh) a7).isSome = true)
    (h8 : (evalCompCk cap tg false (.cons s8 sh) a8).isSome = true)
    (h9 : (evalCompCk cap tg false (.cons s9 sh) a9).isSome = true)
    (h10 : (evalCompCk cap tg false (.cons s10 sh) a10).isSome = true)
    (h11 : (evalCompCk cap tg false (.cons s11 sh) a11).isSome = true)
    (h12 : (evalCompCk cap tg false (.cons s12 sh) a12).isSome = true) :
    (evalCompCk cap tg false sh (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).isSome = true := by
  unfold dispatchAuthQ
  refine isSome_caseSum hq h1 ?_
  refine isSome_caseSum rfl (by apply isSome_wk h2; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h3; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h4; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h5; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h6; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h7; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h8; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h9; intro _ _; rfl) ?_
  refine isSome_caseSum rfl (by apply isSome_wk h10; intro _ _; rfl) ?_
  exact isSome_caseSum rfl (by apply isSome_wk h11; intro _ _; rfl)
    (by apply isSome_wk h12; intro _ _; rfl)

theorem ck_handle_arms_loose_ok (S : Setup) (F : AuthKindFuels) :
    (evalCompCk 932068 false false (.cons ckStShp (.cons (ckQShp S) .nil))
      (prfCkKindHandleC S F)).isSome = true := by
  have isS : ∀ {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} {sa : TyCk a} {sh : EnvCkShp Γ}
      {arm : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) (.prod authRT CkStTy)},
      CkArmStepCert sa sh arm → (evalCompCk 932068 false false (.cons sa sh) arm).isSome = true := by
    rintro _ _ _ _ _ ⟨o, ho, _, _⟩; rw [ho]; rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := ck_handle_per_arm_ok S F
  exact evalCompCk_dispatchAuthQ_isSome (.cons ckStShp (.cons (ckQShp S) .nil)) .v1 rfl _ _ _ _ _ _ _ _ _ _ _ _
    (isS c1) (isS c2) (isS c3) (isS c4) (isS c5) (isS c6)
    (isS c7) (isS c8) (isS c9) (isS c10) (isS c11) (isS c12)

theorem ck_handle_arms_tight_ok (S : Setup) (F : AuthKindFuels) :
    (evalCompCk 30000 true false (.cons ckStShp (.cons (ckQShp S) .nil))
      (prfCkKindHandleC S F)).isSome = true := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := ck_handle_tight_per_arm_ok S F
  exact evalCompCk_dispatchAuthQ_isSome (.cons ckStShp (.cons (ckQShp S) .nil)) .v1 rfl _ _ _ _ _ _ _ _ _ _ _ _
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12

end CapsAndWireBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4
