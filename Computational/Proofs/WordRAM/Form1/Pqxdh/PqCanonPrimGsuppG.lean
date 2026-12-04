/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Per-tag `nativeAnsAG` canonical guarded-support bridge for `Auth.shcr` and `Auth.cpa` (`PqCanonPrimGsuppG`)

Untrusted, proof-side only (`std3` axioms only).

Specializes `PqCanonPrimGsupp2` to `pqAuthPrimIface` under both the per-tag native answer guard
`authPrimAnsAG capG := nativeAnsAG pqAuthPrimAnsBridge capG` (parametric in `capG : AuthPTag → ℕ`,
supporting both uniform caps and per-tag fixed/KEM/SPQR/AEAD caps) and uniform `nativeAnsA nAns`:

1. **`pqBaseSampFn_support_subset`**: `support (pqBaseSampFn w hw s x) ⊆ support ((atomicBaseSamplers 0 Empty).samp s x)`.
2. **`canonGuardOK_nativeAnsAG`** / **`canonGuardOK_nativeAnsA`**: discharges `CanonGuardOK`
   for any `capGc capGa : AuthPTag → ℕ` with `capGc (canonAuthPTag W t) ≤ capGa t`.
3. **Six-phase `gsupp` inclusion + `ReachOK2QY` transfer** generic in any two-stage reduction `R`
   over `pqAuthPrimIface` and specialized to `canonAuShcrR2` (`Auth.shcr`) and `canonAuCpaR2`
   (`Auth.cpa`) via `CanonCompInst.shcrAH_inRange` and `CanonCompInst.cpaH_inRange`.
4. **Exact `Bytes.length` extractors from `nativeAnsAG`** via `9 * bs.length + 1 = (BitCodec.encode bs).length`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG

open _root_.ReductionDsl (Env GameCodec Ty TwoStageCostedReduction atomicBaseSamplers pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH aeadCpa1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths AuthPTagInRange canonAuthPTag
  canonAuthPrimR2 tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2 canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 redQueriesIn2_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2 (CanonGuardOK
  gsupp_canonPrimReSamp_subset reachOK2QY_canonPrimR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pbLay_layEnc sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length pbLay)

/-- Shorthand `AnsPred pqAuthPrimIface` for the per-tag native answer guard. (Definitionally also
an `AnsPred (reSampI pqAuthPrimIface f)` for every `f`.) -/
abbrev authPrimAnsAG (capG : AuthPTag → ℕ) : AnsPred pqAuthPrimIface :=
  nativeAnsAG pqAuthPrimAnsBridge capG

/-! ## 1. Sampler support containment for `pqBaseSampFn` -/

theorem pqBaseSampFn_support_subset (w : ℕ) (hw : 0 < w)
    (s : (atomicBaseSamplers 0 Empty).Samp)
    (x : ((atomicBaseSamplers 0 Empty).sDom s).denote) :
    support (pqBaseSampFn w hw s x) ⊆ support ((atomicBaseSamplers 0 Empty).samp s x) :=
  fun _ hy => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)).subset hy

/-! ## 2. Exact `CanonGuardOK` invariance under `canonAuthPTag` -/

private theorem layEnc_opt_none' {t : Ty pqAtomicSig} (L : Lay t) :
    layEnc (aEnc 0 Empty) (.opt L) none = [false] := by
  simp only [layEnc]

private theorem layEnc_opt_some' {t : Ty pqAtomicSig} (L : Lay t) (v : t.denote) :
    layEnc (aEnc 0 Empty) (.opt L) (some v) = true :: layEnc (aEnc 0 Empty) L v := by
  simp only [layEnc]

private theorem layEnc_prod' {t₁ t₂ : Ty pqAtomicSig} (L₁ : Lay t₁) (L₂ : Lay t₂)
    (v₁ : t₁.denote) (v₂ : t₂.denote) :
    layEnc (aEnc 0 Empty) (.prod L₁ L₂) (v₁, v₂) =
      layEnc (aEnc 0 Empty) L₁ v₁ ++ layEnc (aEnc 0 Empty) L₂ v₂ := by
  simp only [layEnc]

/-- Per-tag `CanonGuardOK` for `authPrimAnsAG`: holds whenever
`capGc (canonAuthPTag W t) ≤ capGa t`. -/
theorem canonGuardOK_nativeAnsAG (W : CanonWidths) (capGc capGa : AuthPTag → ℕ)
    (t : AuthPTag) (hcap : capGc (canonAuthPTag W t) ≤ capGa t) :
    CanonGuardOK W (authPrimAnsAG capGc) (authPrimAnsAG capGa) t := by
  rcases t with t | t
  · cases t <;> exact fun _ y hy => hy.trans hcap
  · cases t with
    | rootCreateChain => exact fun _ y hy => hy.trans hcap
    | chainKdfSeed => exact fun _ y hy => hy.trans hcap
    | chainKdfNext => exact fun _ y hy => hy.trans hcap
    | deriveMsgKeys _ => exact fun _ y hy => hy.trans hcap
    | spqrInitSend p c =>
        intro _ y hy
        change (layEnc sEnc (.opt (.prod (pbLay W.spqrP) (.prod (.opt (pbLay 32)) (pbLay W.spqrC)))) y).length ≤ _ at hy
        change (layEnc sEnc (.opt (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c)))) y).length ≤ _
        rw [sEnc_eq_aEnc] at hy ⊢
        rcases y with _ | ⟨st, s?, msg⟩
        · rw [layEnc_opt_none'] at hy ⊢; exact hy.trans hcap
        · rw [layEnc_opt_some', layEnc_prod', layEnc_prod', pbLay_layEnc, pbLay_layEnc] at hy ⊢
          exact hy.trans hcap
    | spqrInitRecv p c =>
        intro _ y hy
        change (layEnc sEnc (.opt (.prod (pbLay W.spqrP) (.opt (pbLay 32)))) y).length ≤ _ at hy
        change (layEnc sEnc (.opt (.prod (pbLay p) (.opt (pbLay 32)))) y).length ≤ _
        rw [sEnc_eq_aEnc] at hy ⊢
        rcases y with _ | ⟨st, s?⟩
        · rw [layEnc_opt_none'] at hy ⊢; exact hy.trans hcap
        · rw [layEnc_opt_some', layEnc_prod', pbLay_layEnc] at hy ⊢
          exact hy.trans hcap
    | aeadEnc a m c =>
        intro _ y hy
        change (layEnc sEnc (pbLay W.encC) y).length ≤ _ at hy
        change (layEnc sEnc (pbLay c) y).length ≤ _
        rw [sEnc_eq_aEnc, pbLay_layEnc] at hy ⊢
        exact hy.trans hcap
    | aeadDec a c m =>
        intro _ y hy
        change (layEnc sEnc (.opt (pbLay W.decM)) y).length ≤ _ at hy
        change (layEnc sEnc (.opt (pbLay m)) y).length ≤ _
        rw [sEnc_eq_aEnc] at hy ⊢
        cases y with
        | none => rw [layEnc_opt_none'] at hy ⊢; exact hy.trans hcap
        | some bs =>
            rw [layEnc_opt_some', pbLay_layEnc] at hy ⊢
            exact hy.trans hcap

/-! ## 3. Generic two-stage per-phase `gsupp` containment and `ReachOK2QY` -/

private theorem qIn_lift (W : CanonWidths) (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange W t → capGc (canonAuthPTag W t) ≤ capGa t)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : ReductionDsl.Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hU : QueriesIn (AuthPTagInRange W) c) :
    QueriesIn (fun g => AuthPTagInRange W g ∧
      CanonGuardOK W (authPrimAnsAG capGc) (authPrimAnsAG capGa) g) c :=
  QueriesIn.mono (fun g hg => ⟨hg, canonGuardOK_nativeAnsAG W capGc capGa g (hcap g hg)⟩) c hU

section Generic2

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
  (W : CanonWidths) {w : ℕ} (hw : 0 < w)
  (capGc capGa : AuthPTag → ℕ)
  (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)

theorem reachOK2QY_canonPrimR2_G
    (hcap : ∀ t, AuthPTagInRange W t → capGc (canonAuthPTag W t) ≤ capGa t)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {Reach1 Reach2 : ℕ → R.σ.denote → Prop} {ReachP : R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : ℕ} {x : rIn.denote}
    (h : ReachOK2QY R (authPrimAnsAG capGa) Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x) :
    ReachOK2QY (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 W R))
      (authPrimAnsAG capGc) Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x :=
  reachOK2QY_canonPrimR2 (pqBaseSampFn w hw) (pqBaseSampFn_support_subset w hw) W
    (authPrimAnsAG capGc) (authPrimAnsAG capGa) R
    (qIn_lift W capGc capGa hcap R.init hR.init)
    (qIn_lift W capGc capGa hcap R.handlePre hR.handlePre)
    (qIn_lift W capGc capGa hcap R.resume hR.resume)
    (qIn_lift W capGc capGa hcap R.handlePost hR.handlePost) h

end Generic2

/-! ## 4. Specializations to `canonAuShcrR2` (`Auth.shcr`) and `canonAuCpaR2` (`Auth.cpa`) -/

/-- **`ReachOK2QY` transfer for `canonAuShcrR2` (`Auth.shcr`, per-tag `authPrimAnsAG`).** -/
theorem reachOK2QY_canonAuShcrR2_G (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    {Q_in : (authSpec S).Domain → Prop} {YOK : (Bytes × Bytes) → Prop}
    {Reach1 Reach2 : ℕ → (shcrAuth1KeyKindProgH S b).σ.denote → Prop}
    {ReachP : (shcrAuth1KeyKindProgH S b).π.denote → (shcrAuth1KeyKindProgH S b).σ.denote → Prop}
    {q₁ q₂ : ℕ} {x : Bytes × Bytes}
    (h : ReachOK2QY (clampIn2 (shcrAuth1KeyKindProgH S b)) (authPrimAnsAG capGa)
      Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x) :
    ReachOK2QY (canonAuShcrR2 S b w hw) (authPrimAnsAG capGc)
      Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x :=
  reachOK2QY_canonPrimR2_G tightWidths hw capGc capGa (clampIn2 (shcrAuth1KeyKindProgH S b)) hcap
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)) h

/-- **`ReachOK2QY` transfer for `canonAuCpaR2` (`Auth.cpa`, per-tag `authPrimAnsAG`).** -/
theorem reachOK2QY_canonAuCpaR2_G (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    {Q_in : (authSpec S).Domain → Prop} {YOK : Option Bytes → Prop}
    {Reach1 Reach2 : ℕ → (aeadCpa1KeyKindProgH S b).σ.denote → Prop}
    {ReachP : (aeadCpa1KeyKindProgH S b).π.denote → (aeadCpa1KeyKindProgH S b).σ.denote → Prop}
    {q₁ q₂ : ℕ} {x : Unit}
    (h : ReachOK2QY (aeadCpa1KeyKindProgH S b) (authPrimAnsAG capGa)
      Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x) :
    ReachOK2QY (canonAuCpaR2 S b w hw) (authPrimAnsAG capGc)
      Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x :=
  reachOK2QY_canonPrimR2_G tightWidths hw capGc capGa (aeadCpa1KeyKindProgH S b) hcap
    (cpaH_inRange S b) h

/-! ## 5. Per-tag answer byte-length extractors (`9 * |bs| + 1 ≤ capG t`) -/

section AnsLen

variable {capG : AuthPTag → ℕ}

private theorem bytes_len_of_pb_le {m : ℕ+} {bs : Bytes} {C : ℕ}
    (h : (layEnc sEnc (pbLay (ℓ := 0) (Pt := Empty) m) bs).length ≤ C) :
    9 * bs.length + 1 ≤ C := by
  rw [sEnc_eq_aEnc, pbLay_layEnc, bytes_encode_length] at h
  exact h

theorem nativeAnsAG_kemEncaps_le {x : Bytes × Bytes} {ss ct : Bytes}
    (h : authPrimAnsAG capG (.inl .kemEncaps) x (some (ss, ct))) :
    9 * ss.length + 9 * ct.length + 3 ≤ capG (.inl .kemEncaps) := by
  change (layEnc sEnc (.opt (.prod (pbLay 32) (pbLay 1568))) (some (ss, ct))).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_opt_some', layEnc_prod', pbLay_layEnc, pbLay_layEnc] at h
  simp only [List.length_cons, List.length_append, bytes_encode_length] at h
  omega

theorem nativeAnsAG_kemDecaps_le {x : Bytes × Bytes} {ss : Bytes}
    (h : authPrimAnsAG capG (.inl .kemDecaps) x (some ss)) :
    9 * ss.length + 2 ≤ capG (.inl .kemDecaps) := by
  change (layEnc sEnc (.opt (pbLay 32)) (some ss)).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_opt_some', pbLay_layEnc] at h
  simp only [List.length_cons, bytes_encode_length] at h
  omega

theorem nativeAnsAG_spqrInitSend_le {p c : ℕ+}
    {x : (pqAuthPrimIface.dom (Sum.inr (.spqrInitSend p c))).denote}
    {st : Bytes} {s? : Option Bytes} {msg : Bytes}
    (h : authPrimAnsAG capG (.inr (.spqrInitSend p c)) x (some (st, s?, msg))) :
    9 * st.length + 9 * msg.length + 4 ≤ capG (.inr (.spqrInitSend p c)) ∧
      (∀ ss, s? = some ss → 9 * ss.length + 1 ≤ capG (.inr (.spqrInitSend p c))) := by
  change (layEnc sEnc (.opt (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c))))
    (some (st, s?, msg))).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_opt_some', layEnc_prod', layEnc_prod', pbLay_layEnc, pbLay_layEnc] at h
  cases s? with
  | none =>
      rw [layEnc_opt_none'] at h
      simp only [List.length_cons, List.length_nil, List.length_append, bytes_encode_length] at h
      exact ⟨by omega, fun _ hs => nomatch hs⟩
  | some ss =>
      rw [layEnc_opt_some', pbLay_layEnc] at h
      simp only [List.length_cons, List.length_append, bytes_encode_length] at h
      refine ⟨by omega, fun ss' hs => ?_⟩
      cases hs; omega

theorem nativeAnsAG_spqrInitRecv_le {p c : ℕ+}
    {x : (pqAuthPrimIface.dom (Sum.inr (.spqrInitRecv p c))).denote}
    {st : Bytes} {s? : Option Bytes}
    (h : authPrimAnsAG capG (.inr (.spqrInitRecv p c)) x (some (st, s?))) :
    9 * st.length + 3 ≤ capG (.inr (.spqrInitRecv p c)) ∧
      (∀ ss, s? = some ss → 9 * ss.length + 1 ≤ capG (.inr (.spqrInitRecv p c))) := by
  change (layEnc sEnc (.opt (.prod (pbLay p) (.opt (pbLay 32)))) (some (st, s?))).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_opt_some', layEnc_prod', pbLay_layEnc] at h
  cases s? with
  | none =>
      rw [layEnc_opt_none'] at h
      simp only [List.length_cons, List.length_nil, List.length_append, bytes_encode_length] at h
      exact ⟨by omega, fun _ hs => nomatch hs⟩
  | some ss =>
      rw [layEnc_opt_some', pbLay_layEnc] at h
      simp only [List.length_cons, List.length_append, bytes_encode_length] at h
      refine ⟨by omega, fun ss' hs => ?_⟩
      cases hs; omega

theorem nativeAnsAG_aeadEnc_le {a m c : ℕ+}
    {x : (pqAuthPrimIface.dom (Sum.inr (.aeadEnc a m c))).denote}
    {ct : Bytes} (h : authPrimAnsAG capG (.inr (.aeadEnc a m c)) x ct) :
    9 * ct.length + 1 ≤ capG (.inr (.aeadEnc a m c)) :=
  bytes_len_of_pb_le (m := c) h

theorem nativeAnsAG_aeadDec_le {a c m : ℕ+}
    {x : (pqAuthPrimIface.dom (Sum.inr (.aeadDec a c m))).denote}
    {pt : Bytes} (h : authPrimAnsAG capG (.inr (.aeadDec a c m)) x (some pt)) :
    9 * pt.length + 2 ≤ capG (.inr (.aeadDec a c m)) := by
  change (layEnc sEnc (.opt (pbLay m)) (some pt)).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_opt_some', pbLay_layEnc] at h
  simp only [List.length_cons, bytes_encode_length] at h
  omega

theorem nativeAnsAG_hkdfDerive96_le {m : ℕ+} {x : Bytes} {k1 k2 k3 : Bytes}
    (h : authPrimAnsAG capG (.inl (.hkdfDerive96 m)) x (k1, k2, k3)) :
    9 * k1.length + 9 * k2.length + 9 * k3.length + 3 ≤ capG (.inl (.hkdfDerive96 m)) := by
  change (layEnc sEnc (.prod (pbLay 32) (.prod (pbLay 32) (pbLay 32))) (k1, k2, k3)).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_prod', layEnc_prod', pbLay_layEnc, pbLay_layEnc, pbLay_layEnc] at h
  simp only [List.length_append, bytes_encode_length] at h
  omega

theorem nativeAnsAG_rootCreateChain_le {x : Bytes × Bytes} {rk ck : Bytes}
    (h : authPrimAnsAG capG (.inr .rootCreateChain) x (rk, ck)) :
    9 * rk.length + 9 * ck.length + 2 ≤ capG (.inr .rootCreateChain) := by
  change (layEnc sEnc (.prod (pbLay 32) (pbLay 32)) (rk, ck)).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_prod', pbLay_layEnc, pbLay_layEnc] at h
  simp only [List.length_append, bytes_encode_length] at h
  omega

theorem nativeAnsAG_deriveMsgKeys_le {s : ℕ+}
    {x : (pqAuthPrimIface.dom (Sum.inr (.deriveMsgKeys s))).denote}
    {ck mk iv : Bytes}
    (h : authPrimAnsAG capG (.inr (.deriveMsgKeys s)) x (ck, mk, iv)) :
    9 * ck.length + 9 * mk.length + 9 * iv.length + 3 ≤ capG (.inr (.deriveMsgKeys s)) := by
  change (layEnc sEnc (.prod (pbLay 32) (.prod (pbLay 32) (pbLay 16))) (ck, mk, iv)).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_prod', layEnc_prod', pbLay_layEnc, pbLay_layEnc, pbLay_layEnc] at h
  simp only [List.length_append, bytes_encode_length] at h
  omega

theorem nativeAnsAG_x25519_le {x : Bytes × Bytes} {y : Bytes}
    (h : authPrimAnsAG capG (.inl .x25519) x y) :
    9 * y.length + 1 ≤ capG (.inl .x25519) :=
  bytes_len_of_pb_le (m := 32) h

theorem nativeAnsAG_x25519Base_le {x : Bytes} {y : Bytes}
    (h : authPrimAnsAG capG (.inl .x25519Base) x y) :
    9 * y.length + 1 ≤ capG (.inl .x25519Base) :=
  bytes_len_of_pb_le (m := 32) h

theorem nativeAnsAG_pow8_le {x : Bytes} {y : Bytes}
    (h : authPrimAnsAG capG (.inl .pow8) x y) :
    9 * y.length + 1 ≤ capG (.inl .pow8) :=
  bytes_len_of_pb_le (m := 32) h

theorem nativeAnsAG_sigPkGen_le {x : Bytes} {y : Bytes}
    (h : authPrimAnsAG capG (.inl .sigPkGen) x y) :
    9 * y.length + 1 ≤ capG (.inl .sigPkGen) :=
  bytes_len_of_pb_le (m := 32) h

theorem nativeAnsAG_sigSign_le {m : ℕ+}
    {x : (pqAuthPrimIface.dom (Sum.inl (.sigSign m))).denote} {y : Bytes}
    (h : authPrimAnsAG capG (.inl (.sigSign m)) x y) :
    9 * y.length + 1 ≤ capG (.inl (.sigSign m)) :=
  bytes_len_of_pb_le (m := 64) h

theorem nativeAnsAG_kemKeyGen_le {x : Bytes} {pk sk : Bytes}
    (h : authPrimAnsAG capG (.inl .kemKeyGen) x (pk, sk)) :
    9 * pk.length + 9 * sk.length + 2 ≤ capG (.inl .kemKeyGen) := by
  change (layEnc sEnc (.prod (pbLay 1568) (pbLay 3168)) (pk, sk)).length ≤ _ at h
  rw [sEnc_eq_aEnc, layEnc_prod', pbLay_layEnc, pbLay_layEnc] at h
  simp only [List.length_append, bytes_encode_length] at h
  omega

theorem nativeAnsAG_chainKdfSeed_le {x : Bytes} {y : Bytes}
    (h : authPrimAnsAG capG (.inr .chainKdfSeed) x y) :
    9 * y.length + 1 ≤ capG (.inr .chainKdfSeed) :=
  bytes_len_of_pb_le (m := 32) h

theorem nativeAnsAG_chainKdfNext_le {x : Bytes} {y : Bytes}
    (h : authPrimAnsAG capG (.inr .chainKdfNext) x y) :
    9 * y.length + 1 ≤ capG (.inr .chainKdfNext) :=
  bytes_len_of_pb_le (m := 32) h

end AnsLen

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG
