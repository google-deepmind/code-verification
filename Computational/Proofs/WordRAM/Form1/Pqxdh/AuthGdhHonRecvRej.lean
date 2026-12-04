/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

/-!
# Honest recv arms reject malformed KEM ciphertexts (`AuthGdhHonRecvRej`)

Untrusted, proof-side only.

* `auKemRejP`: honest `kemDecaps` answers on ciphertexts of length `≠ 1568` are `none`.
* `auKemRejP_of_honW`: implied by the honest-wire guard (`kemDecaps_len_reject`).
* `auTGdh_honHandle_gsupp_rawRej`: the canonical→raw transfer, strengthened by `auKemRejP`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (primImpl QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (PTag)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (honW auHonAnsP_truncVal
  auTGdhHonAns gsupp_canonKiTruncReSamp_hon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (truncVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (auAuthSigDdhCapG_canon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (pqBaseSampFn_support_subsetG)

open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy mapComp mapExpr tlAuthSigDdh)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqSig pqGapDhIface)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)

/-! ## 1. The KEM-rejection answer predicate -/

/-- Honest `kemDecaps` answers on ciphertexts of length `≠ 1568` are `none`. -/
@[expose] def auKemRejP : AnsPred pqAuthSigAndDdhIface
  | .inl (.inl .kemDecaps), x, y => x.2.length ≠ 1568 → y = none
  | _, _, _ => True

theorem auKemRejP_of_honW (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote)
    (h : honW W g x y) : auKemRejP g x y := by
  rcases g with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) |
      _) | _
  all_goals first
    | exact trivial
    | (obtain ⟨a, ⟨P, hP, -, ha⟩, rfl⟩ := h
       obtain ⟨sk, ct⟩ := x
       intro hct
       change a ∈ support (primImpl P (.kemDecaps sk ct)) at ha
       simp only [primImpl, support_pure] at ha
       change a = none
       rw [ha]
       exact hP.kemDecaps_len_reject sk ct hct)

theorem auKemRejP_truncVal (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote)
    (h : auKemRejP g x y) : auKemRejP g x (truncVal (pqAuthSigAndDdhIface.cod g) y) := by
  rcases g with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) |
      _) | _
  all_goals first
    | exact trivial
    | (intro hct
       change _ = none
       rw [h hct]
       rfl)

/-- Strengthened raw inner predicate. -/
@[expose] def auHonRejP : AnsPred pqAuthSigAndDdhIface := fun g x y =>
  (auHonAnsP g x y ∧ auKemRejP g x y) ∧
    nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x y

/-! ## 2. Strengthened canonical→raw transfer -/

/-- **Honest handle transfer with KEM rejection**. -/
theorem auTGdh_honHandle_gsupp_rawRej
    (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (a1g2KindProgH S b).σ.denote) (x : authQueryAtomicTy.denote) :
    gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons x .nil))) ⊆
      gsupp pqAuthSigAndDdhIface auHonRejP
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))) :=
  gsupp_canonKiTruncReSamp_hon tightWidths _ (fun g x y => auHonAnsP g x y ∧ auKemRejP g x y)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le)
    (fun g x _ ⟨a, ha, hy⟩ =>
      ⟨hy ▸ Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns.auHonAnsP_of_sigDdhHonest
          tightWidths g x a ha,
        auKemRejP_of_honW tightWidths g x _ ⟨a, ha, hy⟩⟩)
    (fun g x y h => ⟨auHonAnsP_truncVal g x y h.1, auKemRejP_truncVal g x y h.2⟩) _
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).handle _

/-! ## 3. Dispatch to the recv arms -/

private theorem wireEval_caseSum_inl' {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {U V R : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum U V)}
    {l : Comp pqAtomicOps I (U :: Γ) R} {r : Comp pqAtomicOps I (V :: Γ) R}
    {ρ : Env Γ} {x : U.denote} (he : e.eval ρ = .inl x) :
    wireEval (.caseSum e l r) ρ = wireEval l (.cons x ρ) := by
  dsimp only [wireEval]; rw [he]

private theorem wireEval_caseSum_inr' {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {U V R : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum U V)}
    {l : Comp pqAtomicOps I (U :: Γ) R} {r : Comp pqAtomicOps I (V :: Γ) R}
    {ρ : Env Γ} {y : V.denote} (he : e.eval ρ = .inr y) :
    wireEval (.caseSum e l r) ρ = wireEval r (.cons y ρ) := by
  dsimp only [wireEval]; rw [he]

section Disp

variable {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
  {qE : Expr pqAtomicOps Γ authQueryAtomicTy} {ρ : Env Γ}
  {a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out}
  {a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
  {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
  {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
  {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
  {a9 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 192 :: Γ) out}
  {a10 : Comp pqAtomicOps I (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out}
  {a11 : Comp pqAtomicOps I (.unit :: Γ) out}
  {a12 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 32 :: Γ) out}

theorem wireEval_dispatchAuthQ_recvOpk {x : authRecvQAtomicTy.denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a7 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

theorem wireEval_dispatchAuthQ_recvNoOpk {x : authRecvQAtomicTy.denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a8 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

theorem wireEval_dispatchAuthQ_sendOpk {x : authSendQAtomicTy.denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inl x))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a5 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

theorem wireEval_dispatchAuthQ_sendNoOpk {x : authSendQAtomicTy.denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl x)))))) :
    wireEval (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ρ =
      wireEval a6 (.cons x ρ) := by
  unfold dispatchAuthQ
  rw [wireEval_caseSum_inr' hq, wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl,
    wireEval_caseSum_inr' rfl, wireEval_caseSum_inr' rfl, wireEval_caseSum_inl' rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.wireEval_compRename _ _ _ _
    (fun v => by cases v <;> rfl)

end Disp

/-! ## 4. Response invariants through `mapComp tlAuthSigDdh ∘ liftGdhComp` -/

section AllG

variable (A : AnsPred pqAuthSigAndDdhIface)

/-- Every guarded-support output of the lifted legacy computation satisfies `P`. -/
@[expose] def AllG {Δ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Δ t)
    (ρ : Env (embedCtx Δ)) (P : (embedTy t).denote → Prop) : Prop :=
  ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (mapComp tlAuthSigDdh (liftGdhComp c)) ρ), P v

variable {A}

theorem allG_ret {Δ : List (Ty pqSig)} {t : Ty pqSig} {e : Expr pqxdhOps Δ t}
    {ρ : Env (embedCtx Δ)} {P : (embedTy t).denote → Prop} (h : P ((mapExpr e).eval ρ)) :
    AllG A (.ret e) ρ P := fun v hv => by
  rw [mem_gsupp_pure hv]; exact h

theorem allG_bind {Δ : List (Ty pqSig)} {t u : Ty pqSig} {c : Comp pqxdhOps pqGapDhIface Δ t}
    {k : Comp pqxdhOps pqGapDhIface (t :: Δ) u} {ρ : Env (embedCtx Δ)}
    {P : (embedTy u).denote → Prop} (h : ∀ x, AllG A k (.cons x ρ) P) :
    AllG A (.bind c k) ρ P := fun v hv => by
  obtain ⟨x, -, hv⟩ := mem_gsupp_bind hv
  exact h x v hv

theorem allG_let {Δ : List (Ty pqSig)} {t u : Ty pqSig} {e : Expr pqxdhOps Δ t}
    {k : Comp pqxdhOps pqGapDhIface (t :: Δ) u} {ρ : Env (embedCtx Δ)}
    {P : (embedTy u).denote → Prop} (h : AllG A k (.cons ((mapExpr e).eval ρ) ρ) P) :
    AllG A (.bind (.ret e) k) ρ P := fun v hv => by
  obtain ⟨x, hx, hv⟩ := mem_gsupp_bind hv
  obtain rfl := mem_gsupp_pure hx
  exact h v hv

theorem allG_ite {Δ : List (Ty pqSig)} {t : Ty pqSig} {b : Expr pqxdhOps Δ .bool}
    {c d : Comp pqxdhOps pqGapDhIface Δ t} {ρ : Env (embedCtx Δ)}
    {P : (embedTy t).denote → Prop} (hc : AllG A c ρ P) (hd : AllG A d ρ P) :
    AllG A (.ite b c d) ρ P := fun v hv => by
  simp only [liftGdhComp, mapComp, wireEval] at hv
  split at hv
  · exact hc v hv
  · exact hd v hv

theorem allG_caseOpt {Δ : List (Ty pqSig)} {a t : Ty pqSig} {e : Expr pqxdhOps Δ (.opt a)}
    {n : Comp pqxdhOps pqGapDhIface Δ t} {s : Comp pqxdhOps pqGapDhIface (a :: Δ) t}
    {ρ : Env (embedCtx Δ)} {P : (embedTy t).denote → Prop}
    (hn : AllG A n ρ P) (hs : ∀ x, AllG A s (.cons x ρ) P) :
    AllG A (.caseOpt e n s) ρ P := fun v hv => by
  simp only [liftGdhComp, mapComp, wireEval] at hv
  split at hv
  · exact hn v hv
  · exact hs _ v hv

theorem allG_caseOpt_none {Δ : List (Ty pqSig)} {a t : Ty pqSig} {e : Expr pqxdhOps Δ (.opt a)}
    {n : Comp pqxdhOps pqGapDhIface Δ t} {s : Comp pqxdhOps pqGapDhIface (a :: Δ) t}
    {ρ : Env (embedCtx Δ)} {P : (embedTy t).denote → Prop}
    (he : (mapExpr e).eval ρ = none) (hn : AllG A n ρ P) :
    AllG A (.caseOpt e n s) ρ P := fun v hv => by
  simp only [liftGdhComp, mapComp, wireEval, he] at hv
  exact hn v hv

/-- At a `kemDecaps` query on a malformed ciphertext, a `auKemRejP`-guarded answer is `none`. -/
theorem allG_kemDecaps {Δ : List (Ty pqSig)} {u : Ty pqSig}
    {e : Expr pqxdhOps Δ (PTag.kemDecaps).dom}
    {k : Comp pqxdhOps pqGapDhIface ((PTag.kemDecaps).cod :: Δ) u} {ρ : Env (embedCtx Δ)}
    {P : (embedTy u).denote → Prop}
    (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (hlen : ((mapExpr e).eval ρ).2.length ≠ 1568) (hk : AllG A k (.cons none ρ) P) :
    AllG A (.bind (Comp.query (I := pqGapDhIface) (Sum.inl PTag.kemDecaps) e) k) ρ P :=
  fun v hv => by
  obtain ⟨y, hy, hv⟩ := mem_gsupp_bind hv
  have hy' := hA _ _ _ (gsupp_query_inr_subset A (.inl (.inl .kemDecaps)) ((mapExpr e).eval ρ) hy)
  have hnone : y = none := hy' hlen
  subst hnone
  exact hk v hv

end AllG

/-! ## 5. The recv shadow body returns `aNone` on a malformed KEM ciphertext -/

section Walk

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (fgRecvShadowB
  fgRecvShadowC sessAuxLegTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (recvQTy fgSimTy)

/-- **Recv shadow rejection.** If the input header's KEM ciphertext has length `≠ 1568`, every
guarded output of `fgRecvShadowB` has response `aNone`. -/
theorem allG_fgRecvShadowB {A : AnsPred pqAuthSigAndDdhIface} (S : Setup) (F : AuthKindFuels)
    (opk : Bool) (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (a : (embedTy (.prod fgSimTy (.prod sessAuxLegTy recvQTy))).denote)
    (hlen : a.2.2.2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    AllG A (fgRecvShadowB S F opk) (.cons a .nil) (fun v => v.1 = Sum.inl ()) := by
  unfold fgRecvShadowB
  refine allG_let (allG_let (allG_let (allG_ite (allG_ret rfl) (allG_let ?_))))
  unfold fgRecvShadowC
  refine allG_let (allG_let (allG_let (allG_let (allG_let ?_))))
  refine allG_ite (allG_ret rfl) (allG_ite (allG_ret rfl) (allG_bind fun _ => ?_))
  refine allG_ite (allG_ret rfl) (allG_caseOpt (allG_ret rfl) fun _ => ?_)
  refine allG_caseOpt (allG_ret rfl) fun _ => allG_bind fun _ => ?_
  refine allG_caseOpt (allG_ret rfl) fun _ => allG_let (allG_bind fun _ => allG_bind fun _ => ?_)
  exact allG_ite (allG_ret rfl) (allG_kemDecaps hA hlen (allG_caseOpt_none rfl (allG_ret rfl)))

end Walk

/-! ## 6. The recv arms, the raw handle, and the canonical handle -/

section Arm

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gArm_recv
  a1g2ShadowStTy liftGdh1 a1gWrapCoreArm fgCoreArm_recv fgCoreOutTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_sendH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authRespAtomicTy)
open _root_.SignalPqxdh (AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec)

theorem gsupp_liftGdh1 {A : AnsPred pqAuthSigAndDdhIface} {a out : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)} (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {y : (embedTy out).denote}
    (hy : y ∈ gsupp pqAuthSigAndDdhIface A (wireEval (liftGdh1 c argE) ρ)) :
    y ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (mapComp tlAuthSigDdh (liftGdhComp c)) (.cons (argE.eval ρ) .nil)) := by
  obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
  obtain rfl := mem_gsupp_pure hx
  refine cast (congrArg (fun w => y ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hy
  exact wireEval_rename _ _ _ _ (fun v => match v with | .zero => rfl)

/-- **Generic wrapper lemma.** Every guarded output of `a1gWrapCoreArm F stE core` has a
response that is either `aNone` (halt branch) or the response of a guarded `core` output. -/
theorem gsupp_wrapCoreArm {A : AnsPred pqAuthSigAndDdhIface} (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ : Env Γ)
    {P : authRespAtomicTy.denote → Prop} (hnone : P (Sum.inl ()))
    (hcore : ∀ y ∈ gsupp pqAuthSigAndDdhIface A (wireEval core ρ), P y.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (a1gWrapCoreArm F stE core) ρ), P v.1 := by
  intro v hv
  unfold a1gWrapCoreArm at hv
  dsimp only [wireEval] at hv
  split at hv
  · rw [mem_gsupp_pure hv]; exact hnone
  · obtain ⟨x1, hx1, hv⟩ := mem_gsupp_bind hv
    obtain rfl := mem_gsupp_pure hx1
    obtain ⟨x2, hx2, hv⟩ := mem_gsupp_bind hv
    rw [mem_gsupp_pure hv]
    refine hcore x2 (cast (congrArg (fun w => x2 ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hx2)
    exact wireEval_rename core _ ρ _ (fun _ => rfl)

/-- **Handle → recvOPK arm (generic).** -/
theorem rawHandle_recvOpk_of_arm (S : Setup) (b : QueryBudget) {A : AnsPred pqAuthSigAndDdhIface}
    {P : authRespAtomicTy.denote → Prop} (s : (a1g2KindProgH S b).σ.denote)
    (q : authQueryAtomicTy.denote) (x : authRecvQAtomicTy.denote)
    (hq : q = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))
    (harm : ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval
        (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) (.cons x (.cons s (.cons q .nil)))),
      P v.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons q .nil))), P v.1 := by
  intro v hv
  refine harm v (cast (congrArg (fun w => v ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hv)
  exact wireEval_dispatchAuthQ_recvOpk (qE := .v1) hq

/-- **Handle → recvNoOPK arm (generic).** -/
theorem rawHandle_recvNoOpk_of_arm (S : Setup) (b : QueryBudget)
    {A : AnsPred pqAuthSigAndDdhIface}
    {P : authRespAtomicTy.denote → Prop} (s : (a1g2KindProgH S b).σ.denote)
    (q : authQueryAtomicTy.denote) (x : authRecvQAtomicTy.denote)
    (hq : q = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))
    (harm : ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval
        (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) (.cons x (.cons s (.cons q .nil)))),
      P v.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons q .nil))), P v.1 := by
  intro v hv
  refine harm v (cast (congrArg (fun w => v ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hv)
  exact wireEval_dispatchAuthQ_recvNoOpk (qE := .v1) hq

/-- **Handle → sendOPK arm (generic).** -/
theorem rawHandle_sendOpk_of_arm (S : Setup) (b : QueryBudget) {A : AnsPred pqAuthSigAndDdhIface}
    {P : authRespAtomicTy.denote → Prop} (s : (a1g2KindProgH S b).σ.denote)
    (q : authQueryAtomicTy.denote) (x : authSendQAtomicTy.denote)
    (hq : q = .inr (.inr (.inr (.inr (.inl x)))))
    (harm : ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval
        (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) (.cons x (.cons s (.cons q .nil)))),
      P v.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons q .nil))), P v.1 := by
  intro v hv
  refine harm v (cast (congrArg (fun w => v ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hv)
  exact wireEval_dispatchAuthQ_sendOpk (qE := .v1) hq

/-- **Handle → sendNoOPK arm (generic).** -/
theorem rawHandle_sendNoOpk_of_arm (S : Setup) (b : QueryBudget)
    {A : AnsPred pqAuthSigAndDdhIface}
    {P : authRespAtomicTy.denote → Prop} (s : (a1g2KindProgH S b).σ.denote)
    (q : authQueryAtomicTy.denote) (x : authSendQAtomicTy.denote)
    (hq : q = .inr (.inr (.inr (.inr (.inr (.inl x))))))
    (harm : ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval
        (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) (.cons x (.cons s (.cons q .nil)))),
      P v.1) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons q .nil))), P v.1 := by
  intro v hv
  refine harm v (cast (congrArg (fun w => v ∈ gsupp pqAuthSigAndDdhIface A w) ?_) hv)
  exact wireEval_dispatchAuthQ_sendNoOpk (qE := .v1) hq

end Arm

/-! ## 7. The recv arms reject malformed KEM ciphertexts -/

section Core

set_option linter.constructorNameAsVariable false

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gArm_recv
  a1g2ShadowStTy auxSessSliceE fgCoreArm_recv fgAuthShadowAuxTy sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename exprRename_eval)
open _root_.SignalPqxdh (AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (fgSimTy recvQTy)

attribute [local irreducible]
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB

/-- **Recv core rejection** (abstract expressions; `fgRecvShadowB` kept irreducible). -/
theorem fgCoreArm_recv_aNone {A : AnsPred pqAuthSigAndDdhIface} (S : Setup) (F : AuthKindFuels)
    (opk : Bool) (hA : ∀ g x y, A g x y → auKemRejP g x y) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ authRecvQAtomicTy)
    (ρ : Env Γ) (hlen : (xE.eval ρ).2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    ∀ y ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (fgCoreArm_recv S F opk simE sigBE auxE xE) ρ), y.1 = Sum.inl () := by
  intro y hy
  unfold fgCoreArm_recv at hy
  simp only [wireEval] at hy
  obtain ⟨y1, -, hy⟩ := mem_gsupp_bind hy
  obtain ⟨y2, hy2, hy⟩ := mem_gsupp_bind hy
  have hy1Eq : y.1 = y2.1 := congrArg Prod.fst (mem_gsupp_pure hy)
  let c0 :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB S F opk
  let argE : Expr pqAtomicOps (Ty.prod .nat fgAuthShadowAuxTy :: Γ)
      (embedTy (.prod fgSimTy (.prod sessAuxLegTy recvQTy))) :=
    .pair (exprRename _root_.ReductionDsl.Var.succ simE)
      (.pair (auxSessSliceE (.snd .v0)) (exprRename _root_.ReductionDsl.Var.succ xE))
  let a := argE.eval (.cons y1 ρ)
  have hz := gsupp_liftGdh1 c0 argE (.cons y1 ρ) hy2
  have hx : a.2.2 = xE.eval ρ :=
    exprRename_eval xE (fun {_} v => _root_.ReductionDsl.Var.succ v) ρ (.cons y1 ρ) (fun _ => rfl)
  have ha : a.2.2.2.2.2.1.2.2.2.2.2.length ≠ 1568 := by rw [hx]; exact hlen
  have hAll : ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (mapComp tlAuthSigDdh (liftGdhComp c0)) (.cons a .nil)), v.1 = Sum.inl () :=
    allG_fgRecvShadowB S F opk hA a ha
  exact hy1Eq.trans (hAll y2 hz)

attribute [local irreducible] fgCoreArm_recv

/-- **Recv arm rejection.** On a recv payload whose KEM ciphertext has length `≠ 1568`, every
guarded output of `a1gArm_recv` has response `aNone`. -/
theorem recvArm_aNone {A : AnsPred pqAuthSigAndDdhIface} (S : Setup) (F : AuthKindFuels)
    (opk : Bool) (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (x : authRecvQAtomicTy.denote) (s : a1g2ShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hlen : x.2.2.2.1.2.2.2.2.2.length ≠ 1568) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (a1gArm_recv S F opk) (.cons x (.cons s (.cons q .nil)))), v.1 = Sum.inl () := by
  unfold a1gArm_recv
  exact gsupp_wrapCoreArm (P := fun r => r = Sum.inl ()) F .v1 _ (.cons x (.cons s (.cons q .nil)))
    rfl (fgCoreArm_recv_aNone S F opk hA _ _ _ .v0 (.cons x (.cons s (.cons q .nil))) hlen)

attribute [local irreducible] a1gArm_recv

/-- A recv query whose header KEM ciphertext is malformed (length `≠ 1568`). -/
@[expose] def RecvBadKem {S : Setup} : AuthQuery S → Prop
  | .recvOPK _ _ _ m => m.hdr.kemCt.length ≠ 1568
  | .recvNoOPK _ _ _ m => m.hdr.kemCt.length ≠ 1568
  | _ => False

/-- **Raw recv rejection.** On a malformed-KEM recv query, every guarded output of the raw
`handle` has response `aNone`. -/
theorem auTGdh_recvRej_aNone_raw (S : Setup) (b : QueryBudget) {A : AnsPred pqAuthSigAndDdhIface}
    (hA : ∀ g x y, A g x y → auKemRejP g x y)
    (s : (a1g2KindProgH S b).σ.denote) (t : AuthQuery S) (ht : RecvBadKem t) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1g2KindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      v.1 = Sum.inl () := by
  cases t with
  | recvOPK u i sId m =>
    exact rawHandle_recvOpk_of_arm S b (A := A) (P := fun r => r = Sum.inl ()) s
      ((authCodec S).qenc (.recvOPK u i sId m)) _ rfl
      (recvArm_aNone S (AuthKindFuels.ofBudget S b) true hA _ s _ ht)
  | recvNoOPK u i sId m =>
    exact rawHandle_recvNoOpk_of_arm S b (A := A) (P := fun r => r = Sum.inl ()) s
      ((authCodec S).qenc (.recvNoOPK u i sId m)) _ rfl
      (recvArm_aNone S (AuthKindFuels.ofBudget S b) false hA _ s _ ht)
  | _ => exact ht.elim

end Core

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej
