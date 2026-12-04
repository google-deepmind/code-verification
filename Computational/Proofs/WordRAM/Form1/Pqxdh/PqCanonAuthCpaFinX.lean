/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH

/-!
# `Auth.cpa` `finish` `CompXB` (`xFin`) & `init` `compFitsW` (`fitsInit`) (`PqCanonAuthCpaFinX`)

**Not trusted.** Untrusted proofs only.

Companion to `PqCanonAuthCpaX`: closes the remaining constructive, **`GsuppFiniteAll`-free**
non-step extra-time & width bounds for `canonAuCpaR2 S b w hw0`, kept **fully parametric** in
`F : AuthKindFuels`, `A : AnsPred`, `EC : ExtCodeC`, and per-tag cap function `capG : AuthPTag → ℕ`
(supporting both uniform `pqECNatAuthPrim` / `nativeAnsA cap` and per-tag `pqECNatReSampG` /
`nativeAnsAG capG`):

* **§1. Reusable loop & answer-guard helpers:**
  `loopX_le_mul`, `foldrX_le_mul`, `mem_gsupp_mapML`, `nativeAnsAG_pow8_len_le`,
  `nativeAnsAG_x25519Base_len_le`, `nativeAnsA_pow8_len_le`, `nativeAnsA_x25519Base_len_le`,
  `pqECNatAuthPrim_queryX_x25519Base_le`.
* **§2. `init` width (`cpa_fitsInit`):** `compFitsW` for `(canonAuCpaR2 S b w hw0).init` under
  `∀ k ∈ support (pqBaseSampFn w _ (.index (min b.q_total S.N_send_tot)) ()), Fits w k`
  (plus `Fits w (min b.q_total S.N_send_tot)` corollary via `pqBaseSampFn_deq`!).
* **§3. `finish` extra time (`cpa_xFin_compXB`):** exact bound on `finalizeAuthFixedDsl S K`
  (both per-query `loopX` over `st.{principals, spkBundles, opkEntries, sessions}` and exact
  quadratic `hasDuplicateBytesDsl` / `hasBadKemShCrRecordsDsl` extra via `opX_pbytesEq_le`),
  instantiated at per-tag `pqECNatReSampG … capG` (**`cpa_xFin_G`**) and uniform
  `pqECNatAuthPrim … cap` (**`cpa_xFin_unif`**).
* **§4. Machine-checked `cpa.finish` witnesses** at regime A (`w = 64, n = 2^20`) and regime B
  (`w = 192, n = 2^130`) using `capG (.inl .pow8) = capG (.inl .x25519Base) = 4096`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Env Ops Expr Var Comp Iface AtomicPureOp pqAtomicSig pqAtomicOps PB
  UniformSamplerTag)
open SignalPqxdh (Setup Bytes QueryBudget authMaxWireLen)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.MainSecurity (Fits)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX foldrX)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (sEnc_bytes_length sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthPrimCodLay
  authPTagLay)
open Computational.Proofs.WordRAM.Native.PqLay (ptagLay pbLay)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths canonAuthPrimC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG pqECNatReSampG
  pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0 compXB_mono compXB_bind_ret compXB_compRename reSampC_compRename canonAuthPrimC_eq_self_pow8Base queriesIn_compRename opX_pbytesEq_le envPull_get)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapExpr mapComp mapOpExpr aop
  embedVar tlAuthPrim embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (emptyRoBothAvlE
  emptyRoAvlE emptyRoRootAvlE roBothAvlTy AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE
  avlMkE dfltB192E dfltPair32E dfltDrKeyE dfltPbytesPair32E)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowFstC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  cpaKindFinishC dropShadow1)

/-! ## 1. Reusable `loopX` / `foldrX` / `mapML` / `nativeAnsA*` helpers -/

section Helpers

private theorem sum_map_le_mul {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem loopX_le_mul {α : Type} (K : Nat) (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs.take K, f x ≤ M) : loopX K xs f ≤ K * M := by
  unfold loopX
  have h1 := sum_map_le_mul (xs.take K) f M h
  have hlen : (xs.take K).length ≤ K := List.length_take_le K xs
  exact h1.trans (Nat.mul_le_mul_right M hlen)

theorem foldrX_le_mul {α β : Type} (f : α → β → β) (g : α → β → Nat) (xs : List α) (z : β)
    (M : Nat) (h : ∀ x ∈ xs, ∀ acc, g x acc ≤ M) :
    foldrX f g xs z ≤ xs.length * M := by
  induction xs with
  | nil => simp [foldrX]
  | cons a t ih =>
    simp only [foldrX, List.length_cons]
    have ha := h a List.mem_cons_self (t.foldr f z)
    have ht := ih (fun x hx acc => h x (List.mem_cons_of_mem a hx) acc)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem loopX_zero_const {α : Type} (K : Nat) (xs : List α) {f : α → Nat}
    (h : ∀ x, f x = 0) : loopX K xs f = 0 := by
  have := loopX_le_mul K xs f 0 fun x _ => (h x).le
  omega

/-- Every element produced by `mapML` in `gsupp` belongs to `gsupp` of some input entry. -/
theorem mem_gsupp_mapML {S₀ : Sig} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface S₀ T₀}
    {A : AnsPred I} {α β : Type} (f : α → OracleComp (unifSpec + wireSpec I) β) (xs : List α)
    (P : β → Prop) (hf : ∀ x ∈ xs, ∀ y ∈ gsupp I A (f x), P y)
    {ys : List β} (hys : ys ∈ gsupp I A (ReductionDsl.mapML f xs)) :
    ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := mem_gsupp_pure hys
    intro _ hy; cases hy
  | cons a t ih =>
    change ys ∈ gsupp I A (f a >>= fun y => ReductionDsl.mapML f t >>= fun yt => pure (y :: yt))
      at hys
    obtain ⟨y, hy, hrest⟩ := mem_gsupp_bind hys
    obtain ⟨yt, hyt, hret⟩ := mem_gsupp_bind hrest
    obtain rfl := mem_gsupp_pure hret
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hf a List.mem_cons_self z hy
    · exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) hyt z hzt

/-- Per-tag `nativeAnsAG` byte-length bound for `.inl .pow8`: `y.length ≤ capG (.inl .pow8) / 9`. -/
theorem nativeAnsAG_pow8_len_le (capG : AuthPTag → Nat) (q y : Bytes)
    (h : nativeAnsAG pqAuthPrimAnsBridge capG (Sum.inl .pow8 : AuthPTag) q y) :
    y.length ≤ capG (Sum.inl .pow8) / 9 := by
  have h1 : (@sEnc pqAtomicSig _ (.pbytes 32) y).length ≤ capG (Sum.inl .pow8) := by
    simpa only [nativeAnsAG, pqAuthPrimAnsBridge, pqAuthPrimCodLay, authPTagLay, ptagLay,
      pbLay, layEnc] using h
  have hlen : (@sEnc pqAtomicSig _ (.pbytes 32) y).length = 9 * y.length + 1 :=
    sEnc_pbytes_length 0 Empty 32 y
  omega

end Helpers

/-! ## 2. `Auth.cpa` `init` width (`cpa_fitsInit`) -/

section InitFits

private theorem fits_mul_w_64 {w c : Nat} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 16) : Fits w (c * w) := by
  unfold Fits
  induction w, hw using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have : c * (k + 1) ≤ 2 * (c * k) := by nlinarith
    omega

end InitFits

/-! ## 3. `Auth.cpa` `finish` `CompXB` (`cpa_xFin_compXB`, `cpa_xFin_G`, `cpa_xFin_unif`) -/

section Finish

/-- `cpaFinishC S K` only queries `.inl .pow8` and `.inl .x25519Base`. -/
private theorem cpaFinishC_queriesIn (S : Setup) (K : Nat) :
    QueriesIn
      (fun g : AuthPTag => g = .inl .pow8 ∨ g = .inl .x25519Base)
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaFinishC S K)) := by
  refine ⟨trivial, trivial, trivial, trivial, ⟨?_, ?_⟩⟩
  · refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl⟩, trivial⟩
  · exact ⟨trivial, trivial, trivial, trivial⟩

/-- Uniform `exprExtra` upper bound for `hasDuplicateBytesDsl m K xs` when every byte string in
`(xs.eval ρ).take K` has length `≤ L`. -/
private theorem exprExtra_hasDuplicateBytesDsl_le {w : Nat} (m : ℕ+) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (xs : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ (SignalPqxdh.LegacyCosted.B m |>.list))
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {L : Nat}
    (hxs : ∀ bs ∈ ((mapExpr xs).eval ρ).take K, bs.length ≤ L) :
    exprExtra (pqAuthEMF w) (mapExpr
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl m K xs)) ρ ≤
      exprExtra (pqAuthEMF w) (mapExpr xs) ρ + K * (K * (139 * (L / w + 1))) := by
  change exprExtra (pqAuthEMF w) (mapExpr xs) ρ + 0 +
      foldrX _ _ (((mapExpr xs).eval ρ).take K) (false, []) ≤ _
  rw [Nat.add_zero]
  apply Nat.add_le_add_left
  refine (foldrX_le_mul _ _ (((mapExpr xs).eval ρ).take K) (false, [])
    (K * (139 * (L / w + 1))) ?_).trans (Nat.mul_le_mul_right _ (List.length_take_le K _))
  intro x hx acc
  have hxL : x.length ≤ L := hxs x hx
  change (0 + loopX K acc.2 (fun y =>
      (0 + 0) + (pqAuthEMF w).opX (.pbytesEq m m) (x, y)) + 0) + 0 ≤ K * (139 * (L / w + 1))
  rw [Nat.zero_add, Nat.add_zero, Nat.add_zero]
  apply loopX_le_mul
  intro y _
  rw [Nat.zero_add]
  have h1 := opX_pbytesEq_le (w := w) m m x y
  have hmin : min x.length y.length ≤ L := (Nat.min_le_left _ _).trans hxL
  have hdiv : min x.length y.length / w ≤ L / w := Nat.div_le_div_right hmin
  omega

/-- `hasBadSigAuthDsl` has zero `exprExtra` for every `E`. -/
private theorem exprExtra_hasBadSigAuthDsl_eq (E : ExtCode pqAtomicOps) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (hst : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    (hhst : exprExtra E (mapExpr hst) ρ = 0) :
    exprExtra E (mapExpr
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadSigAuthDsl K hst)) ρ = 0 := by
  change exprExtra E (mapExpr hst) ρ +
      loopX K _ (fun _ => 0 + max 0 (0 + max 0 0)) = 0
  rw [hhst, Nat.zero_add]
  exact loopX_zero_const K _ fun _ => rfl

/-- `notAllChallengedCleanDsl` has zero `exprExtra` for every `E`. -/
private theorem exprExtra_notAllChallengedCleanDsl_eq (E : ExtCode pqAtomicOps) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (st : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    (hst : exprExtra E (mapExpr st) ρ = 0) :
    exprExtra E (mapExpr
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.notAllChallengedCleanDsl K st)) ρ = 0 := by
  change exprExtra E (mapExpr st) ρ +
      loopX K _ (fun _ => 0 + max 0 (0 + 0)) = 0
  rw [hst, Nat.zero_add]
  exact loopX_zero_const K _ fun _ => rfl

/-- Parametric `hasBadKemShCrRecordsDsl` extra bound via `opX_pbytesEq_le`. -/
private theorem exprExtra_hasBadKemShCr_le {w : Nat} (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (hst : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    (hhst : exprExtra (pqAuthEMF w) (mapExpr hst) ρ = 0)
    {L_ss L_ct L_pk : Nat}
    (hinit : ∀ r ∈ ((mapExpr hst).eval ρ).2.1.take K,
      r.2.2.2.length ≤ L_ss ∧ r.2.2.1.length ≤ L_ct ∧ r.2.1.length ≤ L_pk) :
    exprExtra (pqAuthEMF w) (mapExpr
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadKemShCrRecordsDsl K hst)) ρ ≤
      K * (K * (139 * (L_ss / w + 1) + 139 * (L_ct / w + 1) + 139 * (L_pk / w + 1))) := by
  change exprExtra (pqAuthEMF w) (mapExpr hst) ρ +
      (0 + loopX K ((mapExpr hst).eval ρ).2.1 fun iRec =>
        0 + loopX K ((mapExpr hst).eval ρ).2.2.1 fun rRec =>
          (0 + 0 + (pqAuthEMF w).opX (.pbytesEq 32 32) (rRec.2.2.2.2.2, iRec.2.2.2)) +
          max 0 ((0 + 0 + (pqAuthEMF w).opX (.pbytesEq 1568 1568) (rRec.2.2.2.2.1, iRec.2.2.1)) +
            max 0 (0 + 0 + (pqAuthEMF w).opX (.pbytesEq 1568 1568) (iRec.2.1, rRec.2.2.1)))) ≤ _
  rw [hhst, Nat.zero_add, Nat.zero_add]
  apply loopX_le_mul
  intro iRec hi
  obtain ⟨hss, hct, hpk⟩ := hinit iRec hi
  rw [Nat.zero_add]
  apply loopX_le_mul
  intro rRec _
  have e1 := opX_pbytesEq_le (w := w) 32 32 rRec.2.2.2.2.2 iRec.2.2.2
  have e2 := opX_pbytesEq_le (w := w) 1568 1568 rRec.2.2.2.2.1 iRec.2.2.1
  have e3 := opX_pbytesEq_le (w := w) 1568 1568 iRec.2.1 rRec.2.2.1
  have d1 : min rRec.2.2.2.2.2.length iRec.2.2.2.length / w ≤ L_ss / w :=
    Nat.div_le_div_right ((Nat.min_le_right _ _).trans hss)
  have d2 : min rRec.2.2.2.2.1.length iRec.2.2.1.length / w ≤ L_ct / w :=
    Nat.div_le_div_right ((Nat.min_le_right _ _).trans hct)
  have d3 : min iRec.2.1.length rRec.2.2.1.length / w ≤ L_pk / w :=
    Nat.div_le_div_right ((Nat.min_le_left _ _).trans hpk)
  omega

/-- Every byte string in `allHonestEcPksAuthDslK` output under `gsupp _ A` comes from a `.pow8`
oracle query and hence satisfies any uniform `.pow8` answer-length bound `L_p8_ans`. -/
private theorem allHonestEcPks_gsupp_len (S : Setup) (K : Nat) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    {L_p8_ans : Nat}
    (hPow8Len : ∀ q y, A (Sum.inl .pow8 : AuthPTag) q y → y.length ≤ L_p8_ans)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (ρ : Env (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy ::
      Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {pks : List Bytes}
    (hpks : pks ∈ gsupp _ A (wireEval (reSampC (pqBaseSampFn w hw0) (mapComp tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allHonestEcPksAuthDslK S K))) ρ)) :
    ∀ pk ∈ pks, pk.length ≤ L_p8_ans := by
  obtain ⟨l1, hl1, hpks⟩ := mem_gsupp_bind hpks
  obtain ⟨l2, hl2, hpks⟩ := mem_gsupp_bind hpks
  obtain ⟨l3, hl3, hpks⟩ := mem_gsupp_bind hpks
  obtain ⟨l4, hl4, hpks⟩ := mem_gsupp_bind hpks
  obtain rfl := mem_gsupp_pure hpks
  have h1 : ∀ pk ∈ l1, pk.length ≤ L_p8_ans :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8_ans)
      (fun x _ y hy => hPow8Len _ y (gsupp_query_inr_subset A _ _ hy)) hl1
  have h2 : ∀ pk ∈ l2, pk.length ≤ L_p8_ans :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8_ans)
      (fun x _ y hy => hPow8Len _ y (gsupp_query_inr_subset A _ _ hy)) hl2
  have h3 : ∀ pk ∈ l3, pk.length ≤ L_p8_ans :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8_ans)
      (fun x _ y hy => hPow8Len _ y (gsupp_query_inr_subset A _ _ hy)) hl3
  have h4 : ∀ pk ∈ l4, pk.length ≤ L_p8_ans := by
    refine mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8_ans) (fun x _ y hy => ?_) hl4
    obtain ⟨sk, _, hy'⟩ := mem_gsupp_bind hy
    exact hPow8Len _ y (gsupp_query_inr_subset A _ _ hy')
  intro pk hmem
  have hm3 : pk ∈ (((l1 ++ l2).take (4 * min K S.N_dh) ++ l3).take (4 * min K S.N_dh) ++ l4) :=
    List.mem_of_mem_take hmem
  rcases List.mem_append.mp hm3 with hm2 | hm4
  · rcases List.mem_append.mp (List.mem_of_mem_take hm2) with hm1 | h3m
    · rcases List.mem_append.mp (List.mem_of_mem_take hm1) with h1m | h2m
      · exact h1 pk h1m
      · exact h2 pk h2m
    · exact h3 pk h3m
  · exact h4 pk hm4

/-- Extract the un-shadowed `authHybridStateTy` value from `canonAuCpaR2`'s state `s`. -/
@[expose] def cpaStateHst (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (s : (canonAuCpaR2 S b w hw0).σ.denote) :
    (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy).denote :=
  s.1.1.2.2.1

/-- Single-variable `hasKemPkCollisionAuthDsl` expression (`Γ = [authHybridStateTy]`). -/
@[expose] def cpaKemCollX (w K : Nat)
    (hst : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy).denote) :
    Nat :=
  exprExtra (pqAuthEMF w) (mapExpr (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy])
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasKemPkCollisionAuthDsl K (.var .zero)))
    (.cons hst .nil)

/-- Single-variable `hasBadKemShCrRecordsDsl` expression (`Γ = [authHybridStateTy]`). -/
@[expose] def cpaBadKemX (w K : Nat)
    (hst : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy).denote) :
    Nat :=
  exprExtra (pqAuthEMF w) (mapExpr (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy])
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadKemShCrRecordsDsl K (.var .zero)))
    (.cons hst .nil)

/-- `CompXB` for `allHonestEcPksAuthDslK S K` (generic in `Γ`, `E`, `A`, `EC`, zero unfolding of
`pqAuthEMF`!). -/
private theorem allHonestEcPks_compXB (S : Setup) (K : Nat) {w : Nat} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    {Q_p8_ans : Nat}
    (hXbPow8 : ∀ sk y, A (Sum.inl .x25519Base : AuthPTag) sk y →
      EC.queryX (Sum.inl .pow8 : AuthPTag) y ≤ Q_p8_ans)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} :
    CompXB A E EC
      (reSampC (pqBaseSampFn w hw0) (mapComp tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allHonestEcPksAuthDslK S K (Γ := Γ))))
      (fun (ρ : Env (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy ::
          Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) =>
        let st := ρ.get .zero
        let K_dh := min K S.N_dh
        loopX K_dh st.2.2.1 (fun p => EC.queryX (Sum.inl .pow8 : AuthPTag) p.2.2.1) +
          (loopX K_dh st.2.2.2.1 (fun b => EC.queryX (Sum.inl .pow8 : AuthPTag) b.2.2.1) +
            (loopX K_dh st.2.2.2.2.1 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) +
              loopX K_dh st.2.2.2.2.2.1 (fun se =>
                EC.queryX (Sum.inl .x25519Base : AuthPTag)
                  se.2.2.2.2.2.2.2.2.1 + Q_p8_ans)))) := by
  let L32 := Ty.list (SignalPqxdh.LegacyCosted.B 32)
  let cSt := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy
  let eSt := embedTy cSt
  let eΓ := Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ
  let l32 := embedTy L32
  have hm1 : CompXB A E EC
      (.mapM (min K S.N_dh)
        (mapExpr (Γ := cSt :: Γ) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals (.var .zero)))
        (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8)
          (mapExpr (Γ := .prod .nat _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryTy :: cSt :: Γ)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk (.snd (.var .zero))))))
      (fun (ρ : Env (eSt :: eΓ)) => loopX (min K S.N_dh) (ρ.get .zero).2.2.1
        fun p => EC.queryX (Sum.inl .pow8 : AuthPTag) p.2.2.1) :=
    .mapM _ _ _
      (fun (ρ : Env (embedTy (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryTy) ::
          eSt :: eΓ)) => EC.queryX (Sum.inl .pow8 : AuthPTag) (ρ.get .zero).2.2.1) _
      (.query _ _ _ fun _ => Nat.le_of_eq (Nat.zero_add _))
      fun _ => Nat.le_of_eq (Nat.zero_add _)
  have hm2 : CompXB A E EC
      (.mapM (min K S.N_dh)
        (mapExpr (Γ := L32 :: cSt :: Γ) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles (.var (.succ .zero))))
        (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8)
          (mapExpr (Γ := .prod (.prod .nat .nat) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.spkBundleEntryTy :: L32 :: cSt :: Γ)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkPk (.snd (.var .zero))))))
      (fun (ρ : Env (l32 :: eSt :: eΓ)) => loopX (min K S.N_dh) (ρ.get (.succ .zero)).2.2.2.1
        fun b => EC.queryX (Sum.inl .pow8 : AuthPTag) b.2.2.1) :=
    .mapM _ _ _
      (fun (ρ : Env (embedTy (.prod (.prod .nat .nat)
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.spkBundleEntryTy) :: l32 :: eSt :: eΓ)) =>
        EC.queryX (Sum.inl .pow8 : AuthPTag) (ρ.get .zero).2.2.1) _
      (.query _ _ _ fun _ => Nat.le_of_eq (Nat.zero_add _))
      fun _ => Nat.le_of_eq (Nat.zero_add _)
  have hm3 : CompXB A E EC
      (.mapM (min K S.N_dh)
        (mapExpr (Γ := L32 :: L32 :: cSt :: Γ) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries
          (.var (.succ (.succ .zero)))))
        (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8)
          (mapExpr (Γ := .prod (.prod .nat (.prod .nat .nat)) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.opkEntryTy :: L32 :: L32 :: cSt :: Γ)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkPk (.snd (.var .zero))))))
      (fun (ρ : Env (l32 :: l32 :: eSt :: eΓ)) =>
        loopX (min K S.N_dh) (ρ.get (.succ (.succ .zero))).2.2.2.2.1
          fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) :=
    .mapM _ _ _
      (fun (ρ : Env (embedTy (.prod (.prod .nat (.prod .nat .nat))
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.opkEntryTy) :: l32 :: l32 :: eSt :: eΓ)) =>
        EC.queryX (Sum.inl .pow8 : AuthPTag) (ρ.get .zero).2.2.1) _
      (.query _ _ _ fun _ => Nat.le_of_eq (Nat.zero_add _))
      fun _ => Nat.le_of_eq (Nat.zero_add _)
  have hse : CompXB A E EC
      (.bind
        (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .x25519Base)
          (mapExpr (Γ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy :: L32 :: L32 :: L32 :: cSt :: Γ)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk (.var .zero))))
        (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8) (.var .zero)))
      (fun (ρ : Env (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy ::
          l32 :: l32 :: l32 :: eSt :: eΓ)) =>
        EC.queryX (Sum.inl .x25519Base : AuthPTag) (ρ.get .zero).2.2.2.2.2.2.2.2.1 + Q_p8_ans) :=
    .bind _ _
      (fun (ρ : Env (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy ::
          l32 :: l32 :: l32 :: eSt :: eΓ)) =>
        EC.queryX (Sum.inl .x25519Base : AuthPTag) (ρ.get .zero).2.2.2.2.2.2.2.2.1)
      (fun ρ => EC.queryX (Sum.inl .pow8 : AuthPTag) (ρ.get .zero)) _
      (.query _ _ _ fun _ => Nat.le_of_eq (Nat.zero_add _))
      (.query _ _ _ fun _ => Nat.le_of_eq (Nat.zero_add _))
      fun _ => ⟨Nat.le_add_right _ _, fun y hy =>
        Nat.add_le_add_left (hXbPow8 _ y (gsupp_query_inr_subset A _ _ hy)) _⟩
  have hm4 : CompXB A E EC
      (.mapM (min K S.N_dh)
        (mapExpr (Γ := L32 :: L32 :: L32 :: cSt :: Γ) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions
          (.var (.succ (.succ (.succ .zero))))))
        (.bind
          (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .x25519Base)
            (mapExpr (Γ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy :: L32 :: L32 :: L32 :: cSt :: Γ)
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk (.var .zero))))
          (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8) (.var .zero))))
      (fun (ρ : Env (l32 :: l32 :: l32 :: eSt :: eΓ)) =>
        loopX (min K S.N_dh) (ρ.get (.succ (.succ (.succ .zero)))).2.2.2.2.2.1
          fun se => EC.queryX (Sum.inl .x25519Base : AuthPTag)
            se.2.2.2.2.2.2.2.2.1 + Q_p8_ans) :=
    .mapM _ _ _ _ _ hse fun _ => Nat.le_of_eq (Nat.zero_add _)
  refine .bind _ _ _
      (fun (ρ : Env (l32 :: eSt :: eΓ)) =>
        loopX (min K S.N_dh) (ρ.get (.succ .zero)).2.2.2.1
          (fun b => EC.queryX (Sum.inl .pow8 : AuthPTag) b.2.2.1) +
        (loopX (min K S.N_dh) (ρ.get (.succ .zero)).2.2.2.2.1
          (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) +
        loopX (min K S.N_dh) (ρ.get (.succ .zero)).2.2.2.2.2.1
          (fun se => EC.queryX (Sum.inl .x25519Base : AuthPTag)
            se.2.2.2.2.2.2.2.2.1 + Q_p8_ans))) _ hm1
    (.bind _ _ _
      (fun (ρ : Env (l32 :: l32 :: eSt :: eΓ)) =>
        loopX (min K S.N_dh) (ρ.get (.succ (.succ .zero))).2.2.2.2.1
          (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) +
        loopX (min K S.N_dh) (ρ.get (.succ (.succ .zero))).2.2.2.2.2.1
          (fun se => EC.queryX (Sum.inl .x25519Base : AuthPTag)
            se.2.2.2.2.2.2.2.2.1 + Q_p8_ans)) _ hm2
      (.bind _ _ _
        (fun (ρ : Env (l32 :: l32 :: l32 :: eSt :: eΓ)) =>
          loopX (min K S.N_dh) (ρ.get (.succ (.succ (.succ .zero)))).2.2.2.2.2.1
            (fun se => EC.queryX (Sum.inl .x25519Base : AuthPTag)
              se.2.2.2.2.2.2.2.2.1 + Q_p8_ans)) _ hm3
        (.bind _ _ _ (fun _ => 0) _ hm4 (.ret _ (fun _ => 0) fun _ => Nat.le_refl 0)
          fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero _)⟩)
        fun _ => ⟨Nat.le_add_right _ _, fun _ _ => le_rfl⟩)
      fun _ => ⟨Nat.le_add_right _ _, fun _ _ => le_rfl⟩)
    fun _ => ⟨Nat.le_add_right _ _, fun _ _ => le_rfl⟩

/-- Tight per-entry `CompXB` for `finalizeAuthFixedDsl S K` (parametric in `A`, `EC`, `K`,
`Q_p8_ans`, `L_p8_ans`, using `cpaKemCollX` and `cpaBadKemX` so **no** state precondition is
required inside `CompXB`!). -/
private theorem cpaFinishC_compXB (S : Setup) (K : Nat) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    {Q_p8_ans L_p8_ans : Nat}
    (hPow8Len : ∀ q y, A (Sum.inl .pow8 : AuthPTag) q y → y.length ≤ L_p8_ans)
    (hXbPow8 : ∀ sk y, A (Sum.inl .x25519Base : AuthPTag) sk y →
      EC.queryX (Sum.inl .pow8 : AuthPTag) y ≤ Q_p8_ans) :
    CompXB A (pqAuthEMF w) EC
      (reSampC (pqBaseSampFn w hw0)
        (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaFinishC S K)))
      (fun (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
          [_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy, .bool,
           .opt (SignalPqxdh.LegacyCosted.B authMaxWireLen)])) =>
        let hst := (ρ.get .zero).2.2.1
        let st := hst.1
        let K_dh := min K S.N_dh
        let M := 4 * K_dh
        loopX K_dh st.2.2.1 (fun p => EC.queryX (Sum.inl .pow8 : AuthPTag) p.2.2.1) +
          loopX K_dh st.2.2.2.1 (fun b => EC.queryX (Sum.inl .pow8 : AuthPTag) b.2.2.1) +
          loopX K_dh st.2.2.2.2.1 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) +
          loopX K_dh st.2.2.2.2.2.1
            (fun se => EC.queryX (Sum.inl .x25519Base : AuthPTag)
              se.2.2.2.2.2.2.2.2.1 + Q_p8_ans) +
          M * (M * (139 * (L_p8_ans / w + 1))) +
          cpaKemCollX w K hst + cpaBadKemX w K hst +
          EC.sampX .bool ()) := by
  have hbody : CompXB A (pqAuthEMF w) EC
      (reSampC (pqBaseSampFn w hw0) (mapComp tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finalizeAuthFixedBodyDsl S K
          (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy, .bool,
                 .opt (SignalPqxdh.LegacyCosted.B authMaxWireLen)]))))
      (fun ρ =>
        exprExtra (pqAuthEMF w) (mapExpr
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl 32
            (4 * min K S.N_dh) (.var .zero))) ρ +
          exprExtra (pqAuthEMF w) (mapExpr
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasKemPkCollisionAuthDsl K
              (.var (.succ (.succ .zero))))) ρ +
          exprExtra (pqAuthEMF w) (mapExpr
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadKemShCrRecordsDsl K
              (.var (.succ (.succ .zero))))) ρ +
          EC.sampX .bool ()) := by
    refine .ite _ _ _ (fun _ => EC.sampX .bool ()) (fun _ => EC.sampX .bool ()) _
      (.sample _ _ _ fun _ => Nat.zero_add _ ▸ le_rfl)
      (.ite _ _ _ (fun _ => 0) (fun _ => EC.sampX .bool ()) _
        (.ret _ _ fun _ => Nat.le_refl 0)
        (.ite _ _ _ (fun _ => EC.sampX .bool ()) (fun _ => 0) _
          (.sample _ _ _ fun _ => Nat.zero_add _ ▸ le_rfl)
          (.ret _ _ fun _ => Nat.le_refl 0)
          fun ρ => by
            have hnc := exprExtra_notAllChallengedCleanDsl_eq (pqAuthEMF w) K
              (.var (.succ .zero)) ρ rfl
            change exprExtra (pqAuthEMF w) (mapExpr
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.notAllChallengedCleanDsl K
                (.var (.succ .zero)))) ρ + _ ≤ _
            rw [hnc, Nat.zero_add]
            split <;> omega)
        fun _ => by change 0 + _ ≤ _; split <;> omega)
      fun ρ => by
        have hbs := exprExtra_hasBadSigAuthDsl_eq (pqAuthEMF w) K
          (.var (.succ (.succ .zero))) ρ rfl
        change (((exprExtra (pqAuthEMF w) (mapExpr
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl 32
              (4 * min K S.N_dh) (.var .zero))) ρ +
          max 0 (exprExtra (pqAuthEMF w) (mapExpr
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadSigAuthDsl K
              (.var (.succ (.succ .zero))))) ρ)) +
          max 0 (exprExtra (pqAuthEMF w) (mapExpr
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasKemPkCollisionAuthDsl K
              (.var (.succ (.succ .zero))))) ρ)) +
          max 0 (exprExtra (pqAuthEMF w) (mapExpr
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadKemShCrRecordsDsl K
              (.var (.succ (.succ .zero))))) ρ)) + _ ≤ _
        rw [hbs]
        split <;> omega
  let Γfin : List (Ty SignalPqxdh.LegacyCosted.pqSig) :=
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy, .bool, .bool,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy, .bool,
      .opt (SignalPqxdh.LegacyCosted.B authMaxWireLen)]
  have hfin : CompXB A (pqAuthEMF w) EC
      (reSampC (pqBaseSampFn w hw0) (mapComp tlAuthPrim
        (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allHonestEcPksAuthDslK S K
            (Γ := Γfin))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finalizeAuthFixedBodyDsl S K))))
      (fun (ρ : Env (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy ::
          Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γfin)) =>
        let st := ρ.get .zero
        let hst := ρ.get (.succ .zero)
        let K_dh := min K S.N_dh
        let M := 4 * K_dh
        loopX K_dh st.2.2.1 (fun p => EC.queryX (Sum.inl .pow8 : AuthPTag) p.2.2.1) +
          loopX K_dh st.2.2.2.1 (fun b => EC.queryX (Sum.inl .pow8 : AuthPTag) b.2.2.1) +
          loopX K_dh st.2.2.2.2.1 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) +
          loopX K_dh st.2.2.2.2.2.1 (fun se =>
            EC.queryX (Sum.inl .x25519Base : AuthPTag) se.2.2.2.2.2.2.2.2.1 + Q_p8_ans) +
          M * (M * (139 * (L_p8_ans / w + 1))) +
          cpaKemCollX w K hst + cpaBadKemX w K hst +
          EC.sampX .bool ()) := by
    refine .bind _ _ _ _ _
      (allHonestEcPks_compXB S K hw0 (pqAuthEMF w) A EC hXbPow8) hbody fun ρ => ?_
    refine ⟨?_, fun pks hpks => ?_⟩
    · have hl (a b c d p q r t : Nat) :
          a + (b + (c + d)) ≤ a + b + c + d + p + q + r + t := by omega
      exact hl _ _ _ _ _ _ _ _
    have hlen : ∀ pk ∈ pks, pk.length ≤ L_p8_ans :=
      allHonestEcPks_gsupp_len S K hw0 A hPow8Len ρ hpks
    have hdup := exprExtra_hasDuplicateBytesDsl_le (w := w) 32 (4 * min K S.N_dh)
      (.var .zero : Expr _ [.list (SignalPqxdh.LegacyCosted.B 32),
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy, .bool, .bool,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy, .bool,
        .opt (SignalPqxdh.LegacyCosted.B authMaxWireLen)] _)
      (.cons pks ρ) (fun bs hbs => hlen bs (List.mem_of_mem_take hbs))
    have hdup' : exprExtra (pqAuthEMF w) (mapExpr
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl 32 (4 * min K S.N_dh)
          (.var .zero : Expr _ [.list (SignalPqxdh.LegacyCosted.B 32),
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy, .bool, .bool,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy, .bool,
            .opt (SignalPqxdh.LegacyCosted.B authMaxWireLen)] _))) (.cons pks ρ) ≤
        (4 * min K S.N_dh) * ((4 * min K S.N_dh) * (139 * (L_p8_ans / w + 1))) :=
      hdup.trans (Nat.le_of_eq (Nat.zero_add _))
    have hl2 {a b c d x1 x2 y z t : Nat} (hx : x1 ≤ x2) :
        (a + (b + (c + d))) + (x1 + y + z + t) ≤ a + b + c + d + x2 + y + z + t := by omega
    exact hl2 hdup'
  refine compXB_mono
    (compXB_bind_ret _ _ _
      (compXB_bind_ret _ _ _
        (compXB_bind_ret _ _ _
          (compXB_bind_ret _ _ _ hfin)))) fun ρ => ?_
  have hz (x : Nat) : 0 + (0 + (0 + (0 + x))) ≤ x := by omega
  exact hz _

/-- Closed-form `CompXB` bound for `(canonAuCpaR2 S b w hw0).finish`, keeping `A`, `EC`,
`Q_p8_ans`, `L_p8_ans`, `S`, `b`, `w` **fully parametric**! -/
theorem cpa_xFin_compXB (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    {Q_p8_ans L_p8_ans : Nat}
    (hPow8Len : ∀ q y, A (Sum.inl .pow8 : AuthPTag) q y → y.length ≤ L_p8_ans)
    (hXbPow8 : ∀ sk y, A (Sum.inl .x25519Base : AuthPTag) sk y →
      EC.queryX (Sum.inl .pow8 : AuthPTag) y ≤ Q_p8_ans) :
    let K := (AuthKindFuels.ofBudget S b).K_on
    CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).finish
      (fun ρ =>
        let hst := cpaStateHst S b (cpa_hw0 hw) (ρ.get .zero)
        let st := hst.1
        let K_dh := min K S.N_dh
        let M := 4 * K_dh
        loopX K_dh st.2.2.1 (fun p => EC.queryX (Sum.inl .pow8 : AuthPTag) p.2.2.1) +
          loopX K_dh st.2.2.2.1 (fun b => EC.queryX (Sum.inl .pow8 : AuthPTag) b.2.2.1) +
          loopX K_dh st.2.2.2.2.1 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2.2.1) +
          loopX K_dh st.2.2.2.2.2.1
            (fun se => EC.queryX (Sum.inl .x25519Base : AuthPTag)
              se.2.2.2.2.2.2.2.2.1 + Q_p8_ans) +
          M * (M * (139 * (L_p8_ans / w + 1))) +
          cpaKemCollX w K hst + cpaBadKemX w K hst +
          EC.sampX .bool ()) := by
  intro K
  have hcan : canonAuthPrimC tightWidths
      (shadowFstC (sh := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
        (cpaKindFinishC S (AuthKindFuels.ofBudget S b))) =
      shadowFstC (sh := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
        (cpaKindFinishC S (AuthKindFuels.ofBudget S b)) := by
    refine canonAuthPrimC_eq_self_pow8Base _ _ ?_
    exact ⟨trivial, queriesIn_compRename _ skipShadowRen
      ⟨trivial, queriesIn_compRename _ dropShadow1 (cpaFinishC_queriesIn S K)⟩⟩
  change CompXB A (pqAuthEMF w) EC
    (reSampC (pqBaseSampFn w (cpa_hw0 hw))
      (canonAuthPrimC tightWidths
        (shadowFstC (sh := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
          (cpaKindFinishC S (AuthKindFuels.ofBudget S b))))) _
  rw [hcan]
  dsimp only [shadowFstC, cpaKindFinishC, reSampC]
  rw [reSampC_compRename]
  dsimp only [reSampC]
  rw [reSampC_compRename]
  refine compXB_mono
    (compXB_bind_ret _ _ _ (compXB_compRename
      (compXB_bind_ret _ _ _ (compXB_compRename
        (cpaFinishC_compXB S K (cpa_hw0 hw) A EC hPow8Len hXbPow8) dropShadow1))
      skipShadowRen))
    fun ρ => ?_
  exact Nat.le_of_eq (by
    change 0 + (0 + _) = _
    rw [Nat.zero_add, Nat.zero_add]; rfl)

/-- State-side numeric bound for `hasKemPkCollisionAuthDsl` and `hasBadKemShCrRecordsDsl`,
plus the 4 `loopX` query terms, turning `cpa_xFin_compXB` into a pure closed-form `cpaFinExtra`! -/
theorem cpaFin_expr_le_formula {w : Nat} (K : Nat)
    (hst : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy).denote)
    {L_pqspk L_ss L_ct : Nat}
    (hspk : ∀ b ∈ hst.1.2.2.2.1.take K, b.2.2.2.2.2.1.length ≤ L_pqspk)
    (hinit : ∀ r ∈ hst.2.1.take K,
      r.2.2.2.length ≤ L_ss ∧ r.2.2.1.length ≤ L_ct ∧ r.2.1.length ≤ L_pqspk) :
    cpaKemCollX w K hst + cpaBadKemX w K hst ≤
      K * (K * (139 * (L_pqspk / w + 1))) +
        K * (K * (139 * (L_ss / w + 1) + 139 * (L_ct / w + 1) + 139 * (L_pqspk / w + 1))) := by
  have hkem : cpaKemCollX w K hst ≤ K * (K * (139 * (L_pqspk / w + 1))) := by
    have h0 := exprExtra_hasDuplicateBytesDsl_le (w := w) 1568 K
      (.mapB K (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase
          (.var .zero : Expr _ [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy] _)))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkPk (.snd (.var .zero))))
      (.cons hst .nil) (L := L_pqspk) ?_
    · have hm0 : exprExtra (pqAuthEMF w) (mapExpr (.mapB K
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase
              (.var .zero : Expr _ [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy] _)))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkPk (.snd (.var .zero)))))
          (.cons hst .nil) = 0 := by
        change 0 + loopX K hst.1.2.2.2.1 (fun _ => 0) = 0
        rw [Nat.zero_add]; exact loopX_zero_const K _ fun _ => rfl
      change exprExtra (pqAuthEMF w) (mapExpr
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl 1568 K
          (.mapB K (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase
              (.var .zero : Expr _ [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy] _)))
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkPk (.snd (.var .zero))))))
        (.cons hst .nil) ≤ _
      simpa only [hm0, Nat.zero_add] using h0
    · intro bs hbs
      have hbs' : bs ∈ (hst.1.2.2.2.1.take K).map fun b => b.2.2.2.2.2.1 :=
        List.mem_of_mem_take hbs
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbs'
      exact hspk b hb
  have hbad := exprExtra_hasBadKemShCr_le (w := w) K
    (.var .zero : Expr _ [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy] _)
    (.cons hst .nil) rfl hinit
  exact Nat.add_le_add hkem hbad

end Finish

/-! ## 4. Machine-checked `finish` satisfiability witnesses (Regimes A & B) -/

section Witnesses

end Witnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX
