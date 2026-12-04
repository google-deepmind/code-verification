/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.Layout

/-!
# Compositional `exactX` engine for `canonKiTruncR` (`CanonKiTExactXCore`)

Untrusted, proof-side only. Reusable exact-extra-time (`exactX`) bounding combinators for
`reSampC (pqBaseSampFn w hw) (canonKiTruncC tightWidths (pqSigDdhToAuthC c))` against
`A := kiNRAns keyIndAnsCap`, `E := pqEMF w`, `EC := kiGdhEC w hw = pqECNatAuthSigDdhG w hw (2 ^ 15)`:

1. **Generic `exprExtra` & `exactX` utilities (`§1`):** `loopX_le_of`, `exprExtra_exprRename`,
   `exprExtra_eq_zero_of_noOp`, `wireEval_compRename`, `exactX_compRename`, `exactX_bind_le`,
   `exactX_iter_le`, `exactX_foldM_le`, `exactX_findM_le`, `exactX_anyM_le`, `exactX_mapM_le`,
   `exactX_consumeFirstM_le`.
2. **`kiTComp` / `kiTX` homomorphism (`§2`):** structural step lemmas for
   `kiTX w hw c ρ = exactX (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw) (kiTComp w hw c) ρ`
   across every `Comp` constructor, `compRename`, `runAt1`–`runAt4`, and `dispatchKeyIndQ`.
3. **`truncE` & `widenPBE` `exprExtra` bounds (`§3`):** exact `kiNRAns keyIndAnsCap`
   (`cap = 2 ^ 17 = 131,072` bits → `≤ 14,563` total bytes!) implies every `truncQ` wrapper adds
   **at most `553,592` (`≤ 600,000`)**, and its `gsupp` output satisfies `DeclLe`.
4. **Tight single-query `kiTX` lemmas (`§4`):** covers **all 13 `pqSigAndDdhIface` tags**,
   both linearly in operand byte lengths and at nominal `tightWidths` (`ddh ≤ 232_000`,
   `isCanonical ≤ 3_700_000`, `sigVerify ≤ 5_600_010`, `x25519* / pow8 / sigPkGen ≤ 20_600_000`,
   `sign / sigSign ≤ 24_100_000`, `kemDecaps ≤ 37_100_000`, `kemKeyGen ≤ 41_600_000`,
   `kemEncaps ≤ 52_100_000`, `hkdfDerive96 ≤ 63_100_000`).
5. **AVL map & sampler `kiTX` bounds (`§5`):** `kiTX_avlInsertAtPathC = 0` (`avlRebalanceStepE`
   contains ZERO `AtomicPureOp`s!), `kiTX_avlSearchB192C_le` (`≤ 2 * bits cap * (63 * |key| + 86)
   + 139 * (|key| / w + 1)`), and `kiTX_samplePbytes32C_le` / `kiTX_sampleDrKey96LiftC_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PTag Sig Ty Var bits
  pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (PB pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ runAt2 runAt3 runAt4 runAt5)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlHeightCap avlInsertAtPathC avlRebalanceStepE avlSearchB192C avlTy sampleDrKey96AtomicC
   samplePbytes32C)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT castPB mapQueryComp tightWidths
  widenPBE widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncQuery
  truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (declLe_truncVal
  truncE_eval_eq_truncVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (pqECNatAuthSigDdhG_sampX_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqECNatAuthSigDdhG_ddh_queryX_lin pqEMF_opX_bv256ToPbytes32 pqEMF_opX_bytesEq_le pqEMF_opX_bytesLtOp_le pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesWiden queryX_isCanonical_lin queryX_kemDecaps_lin queryX_kemEncaps_lin queryX_kemKeyGen_lin queryX_pow8_lin queryX_sigPkGen_lin queryX_sigSign_lin queryX_sigVerify_lin queryX_sign_lin queryX_x25519Base_lin queryX_x25519_lin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge pqAuthSigDdhCodLay)

/-! ## 1. Generic `loopX`, `exprExtra`, and `exactX` bounds -/

private theorem sum_map_le_const {α : Type} (f : α → ℕ) (B : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ht := sum_map_le_const f B xs fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Pointwise loop bound: `loopX K xs f ≤ min K xs.length * B ≤ K * B`. -/
theorem loopX_le_min_mul {α : Type} (K B : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ B) :
    loopX K xs f ≤ min K xs.length * B := by
  have hs := sum_map_le_const f B (xs.take K) hf
  rw [List.length_take] at hs
  exact hs

theorem loopX_le_mul {α : Type} (K B : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ B) :
    loopX K xs f ≤ K * B :=
  (loopX_le_min_mul K B xs f hf).trans (Nat.mul_le_mul_right B (Nat.min_le_left K xs.length))

theorem loopX_congr_eq {α : Type} (K : ℕ) (xs : List α) (f g : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x = g x) :
    loopX K xs f = loopX K xs g := by
  change ((xs.take K).map f).sum = ((xs.take K).map g).sum
  rw [List.map_congr_left hf]

theorem nat_sSup_le_const {S : Set ℕ} {B : ℕ} (h : ∀ v ∈ S, v ≤ B) : sSup S ≤ B := by
  by_cases he : S.Nonempty
  · exact csSup_le he h
  · rw [Set.not_nonempty_iff_eq_empty.mp he, csSup_empty]
    exact Nat.zero_le B

section Generic

variable {S : Sig} {O : Ops S}

private theorem foldrX_congr {α β : Type} (f₁ f₂ : α → β → β) (g₁ g₂ : α → β → ℕ) (z : β) :
    ∀ (xs : List α), (∀ x a, f₁ x a = f₂ x a) → (∀ x a, g₁ x a = g₂ x a) →
      foldrX f₁ g₁ xs z = foldrX f₂ g₂ xs z
  | [], _, _ => rfl
  | x :: xs, hf, hg => by
    change g₁ x (xs.foldr f₁ z) + foldrX f₁ g₁ xs z = g₂ x (xs.foldr f₂ z) + foldrX f₂ g₂ xs z
    rw [foldrX_congr f₁ f₂ g₁ g₂ z xs hf hg, hg]
    congr 2
    clear hg
    induction xs with
    | nil => rfl
    | cons y ys ih => simp only [List.foldr_cons, hf, ih]

private theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → ℕ) (z : β) :
    ∀ (xs : List α), (∀ x a, g x a = 0) → foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, hg => by
    change g x (xs.foldr f z) + foldrX f g xs z = 0
    rw [foldrX_zero f g z xs hg, hg]

/-- `exprExtra` is invariant under variable renaming (`exprRename`). -/
theorem exprExtra_exprRename (E : ExtCode O) {Γ Δ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    exprExtra E (exprRename ξ e) ρ' = exprExtra E e ρ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    simp only [exprRename, exprExtra, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    exact iha ξ ρ ρ' hρ
  | op o a iha =>
    simp only [exprRename, exprExtra, iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  | ite c a b ihc iha ihb =>
    simp only [exprRename, exprExtra, ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | tset m i a ihm ihi iha =>
    simp only [exprRename, exprExtra, ihm ξ ρ ρ' hρ, ihi ξ ρ ρ' hρ, iha ξ ρ ρ' hρ]
  | letE x b ihx ihb =>
    simp only [exprRename, exprExtra, ihx ξ ρ ρ' hρ, exprRename_eval x ξ ρ ρ' hρ]
    congr 1
    exact ihb (liftRen ξ) (.cons (x.eval ρ) ρ) (.cons (x.eval ρ) ρ') (by
      intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | caseOpt e n s ihe ihn ihs =>
    simp only [exprRename, exprExtra, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    congr 1
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x =>
      exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | caseSum e l r ihe ihl ihr =>
    simp only [exprRename, exprExtra, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    congr 1
    cases e.eval ρ with
    | inl x =>
      exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
    | inr y =>
      exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    simp only [exprRename, exprExtra, ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ]
    congr 1
    exact loopX_congr_eq K (l.eval ρ) _ _ fun x _ =>
      ihq (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | foldrB K l z f ihl ihz ihf =>
    simp only [exprRename, exprExtra, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    congr 1
    refine foldrX_congr _ _ _ _ (z.eval ρ) ((l.eval ρ).take K) ?_ ?_
    · intro x a
      exact exprRename_eval f (liftRen (liftRen ξ)) (.cons x (.cons a ρ))
        (.cons x (.cons a ρ')) (by
          intro _ v; cases v with
          | zero => rfl
          | succ v => cases v <;> simp [liftRen, Env.get, hρ])
    · intro x a
      exact ihf (liftRen (liftRen ξ)) (.cons x (.cons a ρ)) (.cons x (.cons a ρ')) (by
        intro _ v; cases v with
        | zero => rfl
        | succ v => cases v <;> simp [liftRen, Env.get, hρ])

/-- An expression with **no `.op` nodes** (`exprOpsB (fun _ => false) e = true`) has `exprExtra = 0`. -/
theorem exprExtra_eq_zero_of_noOp (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprOpsB (fun _ => false) e = true) (ρ : Env Γ) :
    exprExtra E e ρ = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => simp [exprOpsB] at h
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha => exact iha h ρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, iha h.1 ρ, ihb h.2 ρ]
  | letE x b ihx ihb =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihx h.1 ρ, ihb h.2 (.cons (x.eval ρ) ρ)]
  | ite c a b ihc iha ihb =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihc h.1 ρ, iha h.2.1 ρ, ihb h.2.2 ρ, Nat.max_self]
  | tset m i a ihm ihi iha =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]
  | caseOpt e n s ihe ihn ihs =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihe h.1 ρ, Nat.zero_add]
    cases e.eval ρ with
    | none => exact ihn h.2.1 ρ
    | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e l r ihe ihl ihr =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihe h.1 ρ, Nat.zero_add]
    cases e.eval ρ with
    | inl a => exact ihl h.2.1 (.cons a ρ)
    | inr b => exact ihr h.2.2 (.cons b ρ)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihl h.1 ρ]
    have hl : loopX K (l.eval ρ) (fun x => exprExtra E q (.cons x ρ)) = 0 :=
      Nat.eq_zero_of_le_zero ((loopX_le_mul K 0 (l.eval ρ) _ fun x _ => by
        rw [ihq h.2 (.cons x ρ)]).trans (by simp))
    omega
  | foldrB K l z f ihl ihz ihf =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    simp only [exprExtra, ihl h.1 ρ, ihz h.2.1 ρ,
      foldrX_zero _ _ (z.eval ρ) ((l.eval ρ).take K) (fun x a => ihf h.2.2 (.cons x (.cons a ρ)))]

section CompLemmas

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem iterM_congr {ι' : Type} {sp : OracleSpec ι'} {σ : Type}
    (f g : σ → OracleComp sp σ) (h : ∀ x, f x = g x) :
    ∀ n x, _root_.ReductionDsl.iterM f n x = _root_.ReductionDsl.iterM g n x
  | 0, _ => rfl
  | n + 1, x => by simp only [_root_.ReductionDsl.iterM, h x]; congr 1; funext y; exact iterM_congr f g h n y

private theorem foldML_congr {ι' : Type} {sp : OracleSpec ι'} {α β : Type}
    (f g : α → β → OracleComp sp β) (h : ∀ x a, f x a = g x a) :
    ∀ a xs, _root_.ReductionDsl.foldML f a xs = _root_.ReductionDsl.foldML g a xs
  | _, [] => rfl
  | a, x :: xs => by
    simp only [_root_.ReductionDsl.foldML, h x a]; congr 1; funext y
    exact foldML_congr f g h y xs

private theorem findML_congr {ι' : Type} {sp : OracleSpec ι'} {α : Type}
    (f g : α → OracleComp sp Bool) (h : ∀ x, f x = g x) :
    ∀ xs, _root_.ReductionDsl.findML f xs = _root_.ReductionDsl.findML g xs
  | [] => rfl
  | x :: xs => by
    simp only [_root_.ReductionDsl.findML, h x]; congr 1; funext b
    cases b <;> [exact findML_congr f g h xs; rfl]

private theorem anyML_congr {ι' : Type} {sp : OracleSpec ι'} {α : Type}
    (f g : α → OracleComp sp Bool) (h : ∀ x, f x = g x) :
    ∀ xs, _root_.ReductionDsl.anyML f xs = _root_.ReductionDsl.anyML g xs
  | [] => rfl
  | x :: xs => by
    simp only [_root_.ReductionDsl.anyML, h x]; congr 1; funext b
    cases b <;> [exact anyML_congr f g h xs; rfl]

private theorem mapML_congr {ι' : Type} {sp : OracleSpec ι'} {α β : Type}
    (f g : α → OracleComp sp β) (h : ∀ x, f x = g x) :
    ∀ xs, _root_.ReductionDsl.mapML f xs = _root_.ReductionDsl.mapML g xs
  | [] => rfl
  | x :: xs => by
    simp only [_root_.ReductionDsl.mapML, h x]; congr 1; funext y
    rw [mapML_congr f g h xs]

private theorem consumeFirstML_congr {ι' : Type} {sp : OracleSpec ι'} {α : Type}
    (f g : α → OracleComp sp Bool)
    (m₁ m₂ : α → α) (hf : ∀ x, f x = g x) (hm : ∀ x, m₁ x = m₂ x) :
    ∀ xs, _root_.ReductionDsl.consumeFirstML f m₁ xs =
      _root_.ReductionDsl.consumeFirstML g m₂ xs
  | [] => rfl
  | x :: xs => by
    simp only [_root_.ReductionDsl.consumeFirstML, hf x]; congr 1; funext b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [consumeFirstML_congr f g m₁ m₂ hf hm xs]
    | true =>
      simp only [↓reduceIte, hm x]

/-- `wireEval` is invariant under variable renaming (`compRename`). -/
theorem wireEval_compRename {Γ Δ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c generalizing Δ with
  | ret e => simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | sample s e => simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | query g e =>
    change wireEval (.query g (exprRename ξ e)) ρ' = wireEval (.query g e) ρ
    simp only [wireEval]
    have he := exprRename_eval e ξ ρ ρ' hρ
    rw [he]
  | bind c k ihc ihk =>
    simp only [compRename, wireEval, ihc ξ ρ ρ' hρ]
    congr 1; funext x
    exact ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
      intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | ite b c d ihc ihd =>
    simp only [compRename, wireEval, exprRename_eval b ξ ρ ρ' hρ]
    cases b.eval ρ <;> [exact ihd ξ ρ ρ' hρ; exact ihc ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x =>
      exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | caseSum e l r ihl ihr =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x =>
      exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
    | inr y =>
      exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | iter n e body ih =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    exact iterM_congr _ _ (fun x => ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
      intro a v; cases v <;> simp [liftRen, Env.get, hρ])) n (e.eval ρ)
  | findM K l p ih =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    exact findML_congr _ _ (fun x => ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
      intro a v; cases v <;> simp [liftRen, Env.get, hρ])) ((l.eval ρ).take K)
  | anyM K l p ih =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    exact anyML_congr _ _ (fun x => ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
      intro a v; cases v <;> simp [liftRen, Env.get, hρ])) ((l.eval ρ).take K)
  | mapM K l f ih =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    exact mapML_congr _ _ (fun x => ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
      intro a v; cases v <;> simp [liftRen, Env.get, hρ])) ((l.eval ρ).take K)
  | consumeFirstM K l p mk ih =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    exact consumeFirstML_congr _ _ _ _
      (fun x => ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ]))
      (fun x => exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ]))
      ((l.eval ρ).take K)
  | foldM K l z f ih =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    exact foldML_congr _ _ (fun x a => ih (liftRen (liftRen ξ)) (.cons x (.cons a ρ))
      (.cons x (.cons a ρ')) (by
        intro _ v; cases v with
        | zero => rfl
        | succ v => cases v <;> simp [liftRen, Env.get, hρ]))
      (z.eval ρ) ((l.eval ρ).take K)

/-- `exactX` is invariant under variable renaming (`compRename`). -/
theorem exactX_compRename (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ Δ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    exactX A E EC (compRename ξ c) ρ' = exactX A E EC c ρ := by
  induction c generalizing Δ with
  | ret e => exact exprExtra_exprRename E e ξ ρ ρ' hρ
  | sample s e =>
    simp only [compRename, exactX, exprExtra_exprRename E e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
  | query g e =>
    simp only [compRename, exactX, exprExtra_exprRename E e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
    simp only [compRename, exactX, ihc ξ ρ ρ' hρ, wireEval_compRename c ξ ρ ρ' hρ]
    congr 2
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])⟩
  | ite b c d ihc ihd =>
    simp only [compRename, exactX, exprExtra_exprRename E b ξ ρ ρ' hρ,
      exprRename_eval b ξ ρ ρ' hρ]
    cases b.eval ρ <;> simp [ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    simp only [compRename, exactX, exprExtra_exprRename E e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    congr 1
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x =>
      exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | caseSum e l r ihl ihr =>
    simp only [compRename, exactX, exprExtra_exprRename E e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    congr 1
    cases e.eval ρ with
    | inl x =>
      exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
    | inr y =>
      exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | iter n e body ih =>
    simp only [compRename, exactX, exprExtra_exprRename E e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    have hbody : ∀ a, wireEval (compRename (liftRen ξ) body) (.cons a ρ') =
        wireEval body (.cons a ρ) := fun a =>
      wireEval_compRename body (liftRen ξ) (.cons a ρ) (.cons a ρ') (by
        intro _ v; cases v <;> simp [liftRen, Env.get, hρ])
    have heq : ∀ k, _root_.ReductionDsl.iterM
        (fun a => wireEval (compRename (liftRen ξ) body) (.cons a ρ')) k (e.eval ρ) =
        _root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ) :=
      fun k => iterM_congr _ _ hbody k (e.eval ρ)
    have hs : {v : ℕ | ∃ k < n, ∃ a ∈ gsupp I A (_root_.ReductionDsl.iterM
          (fun a => wireEval (compRename (liftRen ξ) body) (.cons a ρ')) k (e.eval ρ)),
          v = exactX A E EC (compRename (liftRen ξ) body) (.cons a ρ')} =
        {v : ℕ | ∃ k < n, ∃ a ∈ gsupp I A (_root_.ReductionDsl.iterM
          (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = exactX A E EC body (.cons a ρ)} := by
      ext v; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, a, ha, rfl⟩
        exact ⟨k, hk, a, by rwa [← heq k],
          ih (liftRen ξ) (.cons a ρ) (.cons a ρ') (by
            intro _ v; cases v <;> simp [liftRen, Env.get, hρ])⟩
      · rintro ⟨k, hk, a, ha, rfl⟩
        exact ⟨k, hk, a, by rwa [heq k],
          (ih (liftRen ξ) (.cons a ρ) (.cons a ρ') (by
            intro _ v; cases v <;> simp [liftRen, Env.get, hρ])).symm⟩
    rw [hs]
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    simp only [compRename, exactX, exprExtra_exprRename E l ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ]
    congr 1
    exact loopX_congr_eq K (l.eval ρ) _ _ fun x _ =>
      ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
        intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | consumeFirstM K l p mk ih =>
    simp only [compRename, exactX, exprExtra_exprRename E l ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ]
    congr 1
    exact loopX_congr_eq K (l.eval ρ) _ _ fun x _ => by
      congr 1
      · exact ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
          intro a v; cases v <;> simp [liftRen, Env.get, hρ])
      · exact exprExtra_exprRename E mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (by
          intro a v; cases v <;> simp [liftRen, Env.get, hρ])
  | foldM K l z f ih =>
    simp only [compRename, exactX, exprExtra_exprRename E l ξ ρ ρ' hρ,
      exprExtra_exprRename E z ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    have hf : ∀ x a, wireEval (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons a ρ')) =
        wireEval f (.cons x (.cons a ρ)) := fun x a =>
      wireEval_compRename f (liftRen (liftRen ξ)) (.cons x (.cons a ρ)) (.cons x (.cons a ρ')) (by
        intro _ v; cases v with
        | zero => rfl
        | succ v => cases v <;> simp [liftRen, Env.get, hρ])
    have heq : ∀ k, _root_.ReductionDsl.foldML
        (fun x a => wireEval (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons a ρ')))
        (z.eval ρ) ((l.eval ρ).take k) =
        _root_.ReductionDsl.foldML (fun x a => wireEval f (.cons x (.cons a ρ)))
        (z.eval ρ) ((l.eval ρ).take k) :=
      fun k => foldML_congr _ _ hf (z.eval ρ) ((l.eval ρ).take k)
    have hs : {v : ℕ | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
          ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
            (fun x a => wireEval (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons a ρ')))
            (z.eval ρ) ((l.eval ρ).take k)),
          v = exactX A E EC (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ'))} =
        {v : ℕ | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
          ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
            (fun x a => wireEval f (.cons x (.cons a ρ))) (z.eval ρ) ((l.eval ρ).take k)),
          v = exactX A E EC f (.cons x (.cons acc ρ))} := by
      ext v; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, x, hx, a, ha, rfl⟩
        exact ⟨k, hk, x, hx, a, by rwa [← heq k],
          ih (liftRen (liftRen ξ)) (.cons x (.cons a ρ)) (.cons x (.cons a ρ')) (by
            intro _ v; cases v with
            | zero => rfl
            | succ v => cases v <;> simp [liftRen, Env.get, hρ])⟩
      · rintro ⟨k, hk, x, hx, a, ha, rfl⟩
        exact ⟨k, hk, x, hx, a, by rwa [heq k],
          (ih (liftRen (liftRen ξ)) (.cons x (.cons a ρ)) (.cons x (.cons a ρ')) (by
            intro _ v; cases v with
            | zero => rfl
            | succ v => cases v <;> simp [liftRen, Env.get, hρ])).symm⟩
    rw [hs]

theorem exactX_bind_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (ρ : Env Γ) {B₁ B₂ : ℕ}
    (hc : exactX A E EC c ρ ≤ B₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ B₂) :
    exactX A E EC (.bind c k) ρ ≤ B₁ + B₂ := by
  change exactX A E EC c ρ +
    sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ B₁ + B₂
  refine Nat.add_le_add hc (nat_sSup_le_const ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hk x hx

theorem exactX_bind_ret (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ = exprExtra E e ρ + exactX A E EC k (.cons (e.eval ρ) ρ) := by
  change exprExtra E e ρ +
    sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) = _
  have hgs : gsupp I A (pure (e.eval ρ)) = {e.eval ρ} := by
    ext x; simp [gsupp]
  rw [hgs, Set.image_singleton, csSup_singleton]

theorem exactX_iter_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (ρ : Env Γ) {B : ℕ}
    (hb : ∀ k < n, ∀ a ∈ gsupp I A
        (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      exactX A E EC body (.cons a ρ) ≤ B) :
    exactX A E EC (.iter n e body) ρ ≤ exprExtra E e ρ + n * B := by
  change exprExtra E e ρ + n * sSup _ ≤ _
  refine Nat.add_le_add_left (Nat.mul_le_mul_left n (nat_sSup_le_const ?_)) _
  rintro _ ⟨k, hk, a, ha, rfl⟩
  exact hb k hk a ha

theorem exactX_foldM_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {α β : Ty S} (K : ℕ) (l : Expr O Γ (.list α)) (z : Expr O Γ β)
    (f : Comp O I (α :: β :: Γ) β) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
        (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take k)),
      exactX A E EC f (.cons x (.cons acc ρ)) ≤ B) :
    exactX A E EC (.foldM K l z f) ρ ≤ exprExtra E l ρ + exprExtra E z ρ + K * B := by
  change exprExtra E l ρ + exprExtra E z ρ + K * sSup _ ≤ _
  refine Nat.add_le_add_left (Nat.mul_le_mul_left K (nat_sSup_le_const ?_)) _
  rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
  exact hf k hk x hx acc hacc

theorem exactX_findM_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {α : Ty S} (K : ℕ) (l : Expr O Γ (.list α))
    (p : Comp O I (α :: Γ) .bool) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (l.eval ρ).take K, exactX A E EC p (.cons x ρ) ≤ B) :
    exactX A E EC (.findM K l p) ρ ≤ exprExtra E l ρ + K * B :=
  Nat.add_le_add_left (loopX_le_mul K B (l.eval ρ) _ hp) _

theorem exactX_anyM_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {α : Ty S} (K : ℕ) (l : Expr O Γ (.list α))
    (p : Comp O I (α :: Γ) .bool) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (l.eval ρ).take K, exactX A E EC p (.cons x ρ) ≤ B) :
    exactX A E EC (.anyM K l p) ρ ≤ exprExtra E l ρ + K * B :=
  Nat.add_le_add_left (loopX_le_mul K B (l.eval ρ) _ hp) _

theorem exactX_mapM_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {α β : Ty S} (K : ℕ) (l : Expr O Γ (.list α))
    (f : Comp O I (α :: Γ) β) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ x ∈ (l.eval ρ).take K, exactX A E EC f (.cons x ρ) ≤ B) :
    exactX A E EC (.mapM K l f) ρ ≤ exprExtra E l ρ + K * B :=
  Nat.add_le_add_left (loopX_le_mul K B (l.eval ρ) _ hf) _

theorem exactX_consumeFirstM_le (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {α : Ty S} (K : ℕ) (l : Expr O Γ (.list α))
    (p : Comp O I (α :: Γ) .bool) (mk : Expr O (α :: Γ) α) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (l.eval ρ).take K,
      exactX A E EC p (.cons x ρ) + exprExtra E mk (.cons x ρ) ≤ B) :
    exactX A E EC (.consumeFirstM K l p mk) ρ ≤ exprExtra E l ρ + K * B :=
  Nat.add_le_add_left (loopX_le_mul K B (l.eval ρ) _ hp) _

end CompLemmas

end Generic

/-! ## 2. `kiTComp` / `kiTX` canonicalizer-plus-resampler shorthand -/

/-- Canonicalized, truncated, resampled `pqAuthSigAndDdhIface` computation lifted from a raw
`pqSigAndDdhIface` computation. -/
@[reducible, expose] def kiTComp (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t :=
  reSampC (pqBaseSampFn w hw) (canonKiTruncC tightWidths (pqSigDdhToAuthC c))

/-- Exact extra time of `kiTComp w hw c` at `ρ` under `(kiNRAns keyIndAnsCap, pqEMF w, kiGdhEC w hw)`. -/
@[reducible, expose] noncomputable def kiTX (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) : ℕ :=
  exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw) (kiTComp w hw c) ρ

/-- `gsupp` of `kiTComp w hw c` at `ρ` under `kiNRAns keyIndAnsCap`. -/
@[reducible, expose] def kiTSupp (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) : Set t.denote :=
  gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (wireEval (kiTComp w hw c) ρ)

@[simp] theorem kiTX_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) :
    kiTX w hw (.ret e) ρ = exprExtra (pqEMF w) e ρ := rfl

theorem kiTX_sample_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    (s : pqSigAndDdhIface.smp.Samp) (e : Expr pqAtomicOps Γ (pqSigAndDdhIface.smp.sDom s))
    (ρ : Env Γ) :
    kiTX w hw (.sample s e) ρ ≤ exprExtra (pqEMF w) e ρ + 6 := by
  change exprExtra (pqEMF w) e ρ +
    (pqECNatAuthSigDdhG w hw (2 ^ 15)).sampX s (e.eval ρ) ≤ _
  exact Nat.add_le_add_left (pqECNatAuthSigDdhG_sampX_le w hw (2 ^ 15) s (e.eval ρ)) _

theorem kiTX_bind_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (k : Comp pqAtomicOps pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ) {B₁ B₂ : ℕ}
    (hc : kiTX w hw c ρ ≤ B₁)
    (hk : ∀ x ∈ kiTSupp w hw c ρ, kiTX w hw k (.cons x ρ) ≤ B₂) :
    kiTX w hw (.bind c k) ρ ≤ B₁ + B₂ :=
  exactX_bind_le _ _ _ (kiTComp w hw c) (kiTComp w hw k) ρ hc hk

theorem kiTX_bind_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t)
    (k : Comp pqAtomicOps pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ) :
    kiTX w hw (.bind (.ret e) k) ρ = exprExtra (pqEMF w) e ρ + kiTX w hw k (.cons (e.eval ρ) ρ) :=
  exactX_bind_ret _ _ _ e (kiTComp w hw k) ρ

theorem kiTX_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) :
    kiTX w hw (.ite b c d) ρ =
      exprExtra (pqEMF w) b ρ + (if b.eval ρ then kiTX w hw c ρ else kiTX w hw d ρ) := rfl

theorem kiTX_caseOpt {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {α t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt α)) (n : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (s : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) t) (ρ : Env Γ) :
    kiTX w hw (.caseOpt e n s) ρ =
      exprExtra (pqEMF w) e ρ +
        Option.elim (e.eval ρ) (kiTX w hw n ρ) (fun v => kiTX w hw s (.cons v ρ)) := rfl

theorem kiTX_caseSum {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {α β t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum α β)) (l : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) t)
    (r : Comp pqAtomicOps pqSigAndDdhIface (β :: Γ) t) (ρ : Env Γ) :
    kiTX w hw (.caseSum e l r) ρ =
      exprExtra (pqEMF w) e ρ +
        Sum.elim (fun a => kiTX w hw l (.cons a ρ)) (fun b => kiTX w hw r (.cons b ρ))
          (e.eval ρ) := rfl

theorem kiTX_findM_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {α : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list α))
    (p : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) .bool) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (l.eval ρ).take K, kiTX w hw p (.cons x ρ) ≤ B) :
    kiTX w hw (.findM K l p) ρ ≤ exprExtra (pqEMF w) l ρ + K * B :=
  exactX_findM_le _ _ _ K l (kiTComp w hw p) ρ hp

theorem kiTX_anyM_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {α : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list α))
    (p : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) .bool) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (l.eval ρ).take K, kiTX w hw p (.cons x ρ) ≤ B) :
    kiTX w hw (.anyM K l p) ρ ≤ exprExtra (pqEMF w) l ρ + K * B :=
  exactX_anyM_le _ _ _ K l (kiTComp w hw p) ρ hp

theorem kiTX_mapM_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {α β : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list α))
    (f : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) β) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ x ∈ (l.eval ρ).take K, kiTX w hw f (.cons x ρ) ≤ B) :
    kiTX w hw (.mapM K l f) ρ ≤ exprExtra (pqEMF w) l ρ + K * B :=
  exactX_mapM_le _ _ _ K l (kiTComp w hw f) ρ hf

theorem kiTX_iter_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (n : ℕ) (e : Expr pqAtomicOps Γ t)
    (body : Comp pqAtomicOps pqSigAndDdhIface (t :: Γ) t) (ρ : Env Γ) {B : ℕ}
    (hb : ∀ a : t.denote, kiTX w hw body (.cons a ρ) ≤ B) :
    kiTX w hw (.iter n e body) ρ ≤ exprExtra (pqEMF w) e ρ + n * B :=
  exactX_iter_le _ _ _ n e (kiTComp w hw body) ρ fun _ _ a _ => hb a

theorem kiTX_foldM_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {α β : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list α)) (z : Expr pqAtomicOps Γ β)
    (f : Comp pqAtomicOps pqSigAndDdhIface (α :: β :: Γ) β) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ x ∈ (l.eval ρ).take K, ∀ acc : β.denote, kiTX w hw f (.cons x (.cons acc ρ)) ≤ B) :
    kiTX w hw (.foldM K l z f) ρ ≤
      exprExtra (pqEMF w) l ρ + exprExtra (pqEMF w) z ρ + K * B :=
  exactX_foldM_le _ _ _ K l z (kiTComp w hw f) ρ fun _ _ x hx acc _ => hf x hx acc

private theorem exprRename_truncE {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t),
      exprRename ξ (truncE t e) = truncE t (exprRename ξ e)
  | .prod a b, e => by
    simp only [truncE, exprRename, exprRename_truncE ξ a (.fst e), exprRename_truncE ξ b (.snd e)]
  | .opt a, e => by
    simp only [truncE, exprRename]
    change Expr.caseOpt _ _ (.some (exprRename (liftRen ξ) (truncE a (.var .zero)))) =
      Expr.caseOpt _ _ (.some (truncE a (.var .zero)))
    rw [exprRename_truncE (liftRen ξ) a (.var .zero)]; rfl
  | .base b, e => by cases b <;> rfl
  | .unit, _ | .bool, _ | .nat, _ | .list _, _ | .tbl _, _ | .sum _ _, _ => rfl

private theorem exprRename_castPB {k M : ℕ+} (h : k = M) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ (PBT k)) :
    exprRename ξ (castPB h e) = castPB h (exprRename ξ e) := by
  subst h; rfl

private theorem exprRename_widenPBE (k M : ℕ+) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ (PBT k)) :
    exprRename ξ (widenPBE k M e) = widenPBE k M (exprRename ξ e) := by
  unfold widenPBE
  split_ifs with h hlt
  · exact exprRename_castPB h ξ e
  · rw [exprRename_castPB _ ξ]; rfl
  · rfl

private theorem exprRename_widenSigDom (m M : ℕ+) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprRename ξ (widenSigDom m M e) = widenSigDom m M (exprRename ξ e) := by
  unfold widenSigDom
  split_ifs with h
  · subst h; rfl
  · simp only [exprRename, exprRename_widenPBE]
    rfl

private theorem compRename_truncQ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compRename ξ (truncQ c) = truncQ (compRename ξ c) := by
  simp only [truncQ, compRename]
  congr 1; congr 1
  exact exprRename_truncE (liftRen ξ) t (.var .zero)

private theorem kiTComp_compRename_comm {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    kiTComp w hw (compRename ξ c) = compRename ξ (kiTComp w hw c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | bind c k ihc ihk =>
    change Comp.bind (kiTComp w hw (compRename ξ c)) (kiTComp w hw (compRename (liftRen ξ) k)) =
      Comp.bind (compRename ξ (kiTComp w hw c)) (compRename (liftRen ξ) (kiTComp w hw k))
    rw [ihc ξ, ihk (liftRen ξ)]
  | ite b c d ihc ihd =>
    change Comp.ite (exprRename ξ b) (kiTComp w hw (compRename ξ c)) (kiTComp w hw (compRename ξ d)) =
      Comp.ite (exprRename ξ b) (compRename ξ (kiTComp w hw c)) (compRename ξ (kiTComp w hw d))
    rw [ihc ξ, ihd ξ]
  | caseOpt e n s ihn ihs =>
    change Comp.caseOpt (exprRename ξ e) (kiTComp w hw (compRename ξ n))
        (kiTComp w hw (compRename (liftRen ξ) s)) =
      Comp.caseOpt (exprRename ξ e) (compRename ξ (kiTComp w hw n))
        (compRename (liftRen ξ) (kiTComp w hw s))
    rw [ihn ξ, ihs (liftRen ξ)]
  | caseSum e l r ihl ihr =>
    change Comp.caseSum (exprRename ξ e) (kiTComp w hw (compRename (liftRen ξ) l))
        (kiTComp w hw (compRename (liftRen ξ) r)) =
      Comp.caseSum (exprRename ξ e) (compRename (liftRen ξ) (kiTComp w hw l))
        (compRename (liftRen ξ) (kiTComp w hw r))
    rw [ihl (liftRen ξ), ihr (liftRen ξ)]
  | iter n e body ih =>
    change Comp.iter n (exprRename ξ e) (kiTComp w hw (compRename (liftRen ξ) body)) =
      Comp.iter n (exprRename ξ e) (compRename (liftRen ξ) (kiTComp w hw body))
    rw [ih (liftRen ξ)]
  | findM K l p ih =>
    change Comp.findM K (exprRename ξ l) (kiTComp w hw (compRename (liftRen ξ) p)) =
      Comp.findM K (exprRename ξ l) (compRename (liftRen ξ) (kiTComp w hw p))
    rw [ih (liftRen ξ)]
  | anyM K l p ih =>
    change Comp.anyM K (exprRename ξ l) (kiTComp w hw (compRename (liftRen ξ) p)) =
      Comp.anyM K (exprRename ξ l) (compRename (liftRen ξ) (kiTComp w hw p))
    rw [ih (liftRen ξ)]
  | mapM K l p ih =>
    change Comp.mapM K (exprRename ξ l) (kiTComp w hw (compRename (liftRen ξ) p)) =
      Comp.mapM K (exprRename ξ l) (compRename (liftRen ξ) (kiTComp w hw p))
    rw [ih (liftRen ξ)]
  | consumeFirstM K l p mk ih =>
    change Comp.consumeFirstM K (exprRename ξ l) (kiTComp w hw (compRename (liftRen ξ) p))
        (exprRename (liftRen ξ) mk) =
      Comp.consumeFirstM K (exprRename ξ l) (compRename (liftRen ξ) (kiTComp w hw p))
        (exprRename (liftRen ξ) mk)
    rw [ih (liftRen ξ)]
  | foldM K l z f ih =>
    change Comp.foldM K (exprRename ξ l) (exprRename ξ z)
        (kiTComp w hw (compRename (liftRen (liftRen ξ)) f)) =
      Comp.foldM K (exprRename ξ l) (exprRename ξ z)
        (compRename (liftRen (liftRen ξ)) (kiTComp w hw f))
    rw [ih (liftRen (liftRen ξ))]
  | query g e =>
    have hre : ∀ {Γ' Δ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}
        (η : ∀ {a}, Var Γ' a → Var Δ' a) (u : Comp pqAtomicOps pqAuthSigAndDdhIface Γ' t'),
        reSampC (pqBaseSampFn w hw) (compRename η u) =
          compRename η (reSampC (pqBaseSampFn w hw) u) := by
      intro Γ' Δ' t' η u
      induction u generalizing Δ' with
      | ret _ | sample _ _ | query _ _ => rfl
      | bind c k ih1 ih2 => simp only [compRename, reSampC, ih1 η, ih2 (liftRen η)]
      | ite _ _ _ ih1 ih2 => simp only [compRename, reSampC, ih1 η, ih2 η]
      | caseOpt _ _ _ ih1 ih2 => simp only [compRename, reSampC, ih1 η, ih2 (liftRen η)]
      | caseSum _ _ _ ih1 ih2 => simp only [compRename, reSampC, ih1 (liftRen η), ih2 (liftRen η)]
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih => simp only [compRename, reSampC, ih (liftRen η)]
      | foldM _ _ _ _ ih => simp only [compRename, reSampC, ih (liftRen (liftRen η))]
    rcases g with pt | (m | ⟨⟩)
    · cases pt with
      | x25519 =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .x25519)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .x25519)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | x25519Base =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .x25519Base)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .x25519Base)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | isCanonical =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .isCanonical)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .isCanonical)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | pow8 =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .pow8)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .pow8)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | sigPkGen =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .sigPkGen)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .sigPkGen)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | kemKeyGen =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .kemKeyGen)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .kemKeyGen)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | kemEncaps =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .kemEncaps)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .kemEncaps)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | kemDecaps =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .kemDecaps)) (exprRename ξ e))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .kemDecaps)) e)))
        rw [← hre ξ, compRename_truncQ ξ]; rfl
      | sigSign m =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.sigSign tightWidths.sig)))
            (widenSigDom m tightWidths.sig (exprRename ξ e)))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.sigSign tightWidths.sig)))
              (widenSigDom m tightWidths.sig e))))
        rw [← hre ξ, compRename_truncQ ξ]
        congr 2
        exact (by simp only [compRename, exprRename_widenSigDom] :
          Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.sigSign tightWidths.sig)))
            (widenSigDom m tightWidths.sig (exprRename ξ e)) =
          compRename ξ (Comp.query (I := pqAuthSigAndDdhIface)
            (Sum.inl (Sum.inl (.sigSign tightWidths.sig))) (widenSigDom m tightWidths.sig e)))
      | sigVerify m =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.sigVerify tightWidths.sig)))
            (widenSigDom m tightWidths.sig (exprRename ξ e)))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.sigVerify tightWidths.sig)))
              (widenSigDom m tightWidths.sig e))))
        rw [← hre ξ, compRename_truncQ ξ]
        congr 2
        exact (by simp only [compRename, exprRename_widenSigDom] :
          Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.sigVerify tightWidths.sig)))
            (widenSigDom m tightWidths.sig (exprRename ξ e)) =
          compRename ξ (Comp.query (I := pqAuthSigAndDdhIface)
            (Sum.inl (Sum.inl (.sigVerify tightWidths.sig))) (widenSigDom m tightWidths.sig e)))
      | hkdfDerive96 m =>
        change reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.hkdfDerive96 tightWidths.hkdf)))
            (widenPBE m tightWidths.hkdf (exprRename ξ e)))) =
          compRename ξ (reSampC (pqBaseSampFn w hw)
            (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.hkdfDerive96 tightWidths.hkdf)))
              (widenPBE m tightWidths.hkdf e))))
        rw [← hre ξ, compRename_truncQ ξ]
        congr 2
        exact (by simp only [compRename, exprRename_widenPBE] :
          Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl (.hkdfDerive96 tightWidths.hkdf)))
            (widenPBE m tightWidths.hkdf (exprRename ξ e)) =
          compRename ξ (Comp.query (I := pqAuthSigAndDdhIface)
            (Sum.inl (Sum.inl (.hkdfDerive96 tightWidths.hkdf))) (widenPBE m tightWidths.hkdf e)))
    · change reSampC (pqBaseSampFn w hw)
        (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inl tightWidths.sig))
          (widenPBE m tightWidths.sig (exprRename ξ e)))) =
        compRename ξ (reSampC (pqBaseSampFn w hw)
          (truncQ (.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inl tightWidths.sig))
            (widenPBE m tightWidths.sig e))))
      rw [← hre ξ, compRename_truncQ ξ]
      congr 2
      exact congrArg (Comp.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inl tightWidths.sig)))
        (exprRename_widenPBE m tightWidths.sig ξ e).symm
    · rfl

/-- `kiTX` is invariant under variable renaming (`compRename`). -/
theorem kiTX_compRename {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    kiTX w hw (compRename ξ c) ρ' = kiTX w hw c ρ := by
  unfold kiTX
  rw [kiTComp_compRename_comm hw ξ c]
  exact exactX_compRename _ _ _ (kiTComp w hw c) ξ ρ ρ' hρ

/-- `kiTSupp` is invariant under variable renaming (`compRename`). -/
theorem kiTSupp_compRename {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    kiTSupp w hw (compRename ξ c) ρ' = kiTSupp w hw c ρ := by
  unfold kiTSupp
  rw [kiTComp_compRename_comm hw ξ c, wireEval_compRename (kiTComp w hw c) ξ ρ ρ' hρ]

theorem kiTX_runAt1 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (c : Comp pqAtomicOps pqSigAndDdhIface [A] R) (ρ : Env Γ) :
    kiTX w hw (runAt1 aE c) ρ = exprExtra (pqEMF w) aE ρ + kiTX w hw c (.cons (aE.eval ρ) .nil) := by
  unfold runAt1
  rw [kiTX_bind_ret]
  congr 1
  exact kiTX_compRename hw c _ (.cons (aE.eval ρ) .nil) (.cons (aE.eval ρ) ρ) (fun v => by
    cases v with
    | zero => rfl
    | succ v => nomatch v)

theorem kiTX_runAt2 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqSigAndDdhIface [A, B] R) (ρ : Env Γ) :
    kiTX w hw (runAt2 aE bE c) ρ =
      exprExtra (pqEMF w) aE ρ + exprExtra (pqEMF w) bE ρ +
        kiTX w hw c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  unfold runAt2
  rw [kiTX_bind_ret, kiTX_bind_ret]
  have ha := exprExtra_exprRename (pqEMF w) aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  have hae := exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  rw [ha, hae, kiTX_compRename hw c _ (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) _ (fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => nomatch v)]
  omega

theorem kiTX_runAt3 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps pqSigAndDdhIface [A, B, C] R) (ρ : Env Γ) :
    kiTX w hw (runAt3 aE bE cE m) ρ =
      exprExtra (pqEMF w) aE ρ + exprExtra (pqEMF w) bE ρ + exprExtra (pqEMF w) cE ρ +
        kiTX w hw m (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) := by
  unfold runAt3
  rw [kiTX_bind_ret, kiTX_bind_ret, kiTX_bind_ret]
  have hb := exprExtra_exprRename (pqEMF w) bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl)
  have hbe := exprRename_eval bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl)
  have ha := exprExtra_exprRename (pqEMF w) aE (fun v => .succ (.succ v)) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)) (fun _ => rfl)
  have hae := exprRename_eval aE (fun v => .succ (.succ v)) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)) (fun _ => rfl)
  rw [hb, hbe, ha, hae, kiTX_compRename hw m _
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) _ (fun v => by
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => nomatch v)]
  omega

theorem kiTX_runAt4 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D)
    (m : Comp pqAtomicOps pqSigAndDdhIface [A, B, C, D] R) (ρ : Env Γ) :
    kiTX w hw (runAt4 aE bE cE dE m) ρ =
      exprExtra (pqEMF w) aE ρ + exprExtra (pqEMF w) bE ρ +
        exprExtra (pqEMF w) cE ρ + exprExtra (pqEMF w) dE ρ +
        kiTX w hw m (.cons (aE.eval ρ) (.cons (bE.eval ρ)
          (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) := by
  unfold runAt4
  rw [kiTX_bind_ret, kiTX_bind_ret, kiTX_bind_ret, kiTX_bind_ret]
  have hc := exprExtra_exprRename (pqEMF w) cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl)
  have hce := exprRename_eval cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl)
  have hb := exprExtra_exprRename (pqEMF w) bE (fun v => .succ (.succ v)) ρ
    (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ)) (fun _ => rfl)
  have hbe := exprRename_eval bE (fun v => .succ (.succ v)) ρ
    (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ)) (fun _ => rfl)
  have ha := exprExtra_exprRename (pqEMF w) aE (fun v => .succ (.succ (.succ v))) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl)
  have hae := exprRename_eval aE (fun v => .succ (.succ (.succ v))) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl)
  rw [hc, hce, hb, hbe, ha, hae, kiTX_compRename hw m _
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) _
    (fun v => by
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => nomatch v)]
  omega

/-! ## 3. `widenPBE` & `truncE` `exprExtra` overhead bounds under `kiNRAns keyIndAnsCap` -/

theorem exprExtra_castPB (w : ℕ) {k M : ℕ+} (h : k = M) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ) :
    exprExtra (pqEMF w) (castPB h e) ρ = exprExtra (pqEMF w) e ρ := by
  subst h; rfl

theorem exprExtra_widenPBE_le (w : ℕ) (k M : ℕ+) (hk : k.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ) :
    exprExtra (pqEMF w) (widenPBE k M e) ρ ≤ exprExtra (pqEMF w) e ρ + 6 := by
  unfold widenPBE
  split_ifs with h hlt
  · rw [exprExtra_castPB]; omega
  · rw [exprExtra_castPB]
    simp only [exprExtra, pqEMF_opX_pbytesWiden]
    omega
  · exfalso; exact h (Subtype.ext (Nat.le_antisymm hk (Nat.not_lt.mp hlt)))

theorem exprExtra_widenSigDom_le (w : ℕ) (m M : ℕ+) (hm : m.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    exprExtra (pqEMF w) (widenSigDom m M e) ρ ≤ exprExtra (pqEMF w) e ρ + 6 := by
  unfold widenSigDom
  split_ifs with h
  · subst h; exact Nat.le_add_right _ _
  · simp only [exprExtra]
    have hw' := exprExtra_widenPBE_le w m M hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    change exprExtra (pqEMF w) (widenPBE m M (.fst (.snd (.var .zero)))) (.cons (e.eval ρ) ρ) ≤ 0 + 6 at hw'
    omega

theorem eval_widenPBE (k M : ℕ+) (hk : k.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ) :
    (widenPBE k M e).eval ρ = e.eval ρ := by
  unfold widenPBE
  split_ifs with h hlt
  · subst h; rfl
  · have hcast : ∀ {a b : ℕ+} (he : a = b) (x : Expr pqAtomicOps Γ (PBT a)),
        (castPB he x).eval ρ = x.eval ρ := by intro a b he x; subst he; rfl
    rw [hcast]; rfl
  · exfalso; exact h (Subtype.ext (Nat.le_antisymm hk (Nat.not_lt.mp hlt)))

theorem eval_widenSigDom (m M : ℕ+) (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom
  split_ifs with h
  · subst h; rfl
  · change ((e.eval ρ).1, ((widenPBE m M (.fst (.snd (.var .zero)))).eval (.cons (e.eval ρ) ρ),
      (e.eval ρ).2.2)) = _
    rw [eval_widenPBE m M hm]; rfl

theorem keyIndAnsCap_eq : keyIndAnsCap = 131072 := by decide

theorem exprExtra_truncE_pbytes (w : ℕ) (k : ℕ+) (bs : Bytes) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) :
    exprExtra (pqEMF w) (truncE (.base (.pbytes k)) (.var .zero : Expr pqAtomicOps (.base (.pbytes k) :: Γ) _))
      (.cons bs ρ) = 38 * bs.length + 66 := by
  simp only [truncE, exprExtra, Expr.eval, Env.get, pqEMF_opX_pbytesTakeK]
  omega

theorem pbytes_len_le_14563_of_lay {k : ℕ+}
    {f : Computational.Proofs.WordRAM.Native.Layout.Frame} {y : Bytes}
    (hy : (layEnc (sEnc (S := pqAtomicSig))
      (.base (ReductionDsl.AtomicSort.pbytes k) f) y).length ≤ keyIndAnsCap) :
    y.length ≤ 14563 := by
  have hc : keyIndAnsCap = 131072 := keyIndAnsCap_eq
  rw [layEnc] at hy
  have hl := sEnc_pbytes_length k y
  omega

theorem pbytes_pair_len_le_14563_of_lay {k₁ k₂ : ℕ+}
    {f₁ f₂ : Computational.Proofs.WordRAM.Native.Layout.Frame} {a b : Bytes}
    (hy : (layEnc (sEnc (S := pqAtomicSig))
      (.prod (.base (ReductionDsl.AtomicSort.pbytes k₁) f₁)
        (.base (ReductionDsl.AtomicSort.pbytes k₂) f₂))
      (a, b)).length ≤ keyIndAnsCap) :
    a.length + b.length ≤ 14563 := by
  have hc : keyIndAnsCap = 131072 := keyIndAnsCap_eq
  simp only [layEnc, List.length_append, sEnc_pbytes_length] at hy
  omega

/-! ## 4. Tight single-query `kiTX` bounds across all 13 `pqSigAndDdhIface` tags -/

/-- Exact `ddh` query extra (`truncQ` is NOT applied to `ddh`!). -/
theorem kiTX_query_ddh_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (pqSigAndDdhIface.dom (Sum.inr (Sum.inr ())))) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inr (Sum.inr ())) e) ρ ≤
      exprExtra (pqEMF w) e ρ +
        1107 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) + 125207 := by
  rcases h_eq : e.eval ρ with ⟨a, b, c⟩
  have h := pqECNatAuthSigDdhG_ddh_queryX_lin (nIO := 2 ^ 15) hw hw192 a b c
  change exprExtra (pqEMF w) e ρ +
    (pqECNatAuthSigDdhG w hw (2 ^ 15)).queryX (Sum.inr (Sum.inr ())) (e.eval ρ) ≤ _
  rw [h_eq]
  exact (Nat.add_le_add_left h _).trans (by dsimp only; omega)

theorem kiTX_query_ddh_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (pqSigAndDdhIface.dom (Sum.inr (Sum.inr ())))) (ρ : Env Γ)
    (h1 : (e.eval ρ).1.length ≤ 32) (h2 : (e.eval ρ).2.1.length ≤ 32)
    (h3 : (e.eval ρ).2.2.length ≤ 32) :
    kiTX w hw (.query (Sum.inr (Sum.inr ())) e) ρ ≤ exprExtra (pqEMF w) e ρ + 232000 :=
  (kiTX_query_ddh_lin hw hw192 e ρ).trans (by omega)

theorem kiTX_query_isCanonical_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.isCanonical) e) ρ ≤
      exprExtra (pqEMF w) e ρ + 1107 * (e.eval ρ).length + 3590400 := by
  have hq := queryX_isCanonical_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ)
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.isCanonical)) = 131072 := by decide
  rw [hcap] at hq
  change exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.bind (.query (Sum.inl (Sum.inl PTag.isCanonical)) e) (.ret (.var .zero))) ρ ≤ _
  refine (exactX_bind_le (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.query (Sum.inl (Sum.inl PTag.isCanonical)) e) (.ret (.var .zero)) ρ
    (B₁ := exprExtra (pqEMF w) e ρ + (1107 * (e.eval ρ).length + 3590400)) (B₂ := 0) ?_ ?_).trans
    (by omega)
  · change exprExtra (pqEMF w) e ρ +
      (pqECNatAuthSigDdhG w hw (2 ^ 15)).queryX (Sum.inl (Sum.inl PTag.isCanonical)) (e.eval ρ) ≤ _
    exact Nat.add_le_add_left (hq.trans (by omega)) _
  · intro _ _; exact le_rfl

theorem kiTX_query_isCanonical_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (hpk : (e.eval ρ).length ≤ 32) :
    kiTX w hw (.query (Sum.inl PTag.isCanonical) e) ρ ≤ exprExtra (pqEMF w) e ρ + 3700000 :=
  (kiTX_query_isCanonical_lin hw hw192 e ρ).trans (by omega)

private theorem pbytes_truncQ_bind_le {w : ℕ} (hw : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) {Q : ℕ}
    (hq : (kiGdhEC w hw).queryX g (e.eval ρ) ≤ Q)
    (htr : ∀ y : (pqAuthSigAndDdhIface.cod g).denote, kiNRAns keyIndAnsCap g (e.eval ρ) y →
      exprExtra (pqEMF w) (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)) (.cons y ρ) ≤ 553460) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
      (.bind (.query (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) g e)
        (.ret (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)))) ρ ≤
      exprExtra (pqEMF w) e ρ + Q + 553460 := by
  refine (exactX_bind_le (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.query (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) g e)
    (.ret (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero))) ρ
    (B₁ := exprExtra (pqEMF w) e ρ + Q) (B₂ := 553460) ?_ ?_).trans (by omega)
  · exact Nat.add_le_add_left hq _
  · intro y hy
    exact htr y (gsupp_query_inr_subset (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) g (e.eval ρ) hy)

private theorem truncE_pbytes_le_553460 (w : ℕ) (k : ℕ+) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {y : Bytes} (hlen : y.length ≤ 14563) :
    exprExtra (pqEMF w) (truncE (.base (.pbytes k)) (.var .zero : Expr pqAtomicOps (.base (.pbytes k) :: Γ) _))
      (.cons y ρ) ≤ 553460 := by
  rw [exprExtra_truncE_pbytes]; omega

theorem kiTX_query_x25519Base_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.x25519Base) e) ρ ≤
      exprExtra (pqEMF w) e ρ + 2205 * (e.eval ρ).length + 20137000 := by
  have hq := queryX_x25519Base_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ)
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.x25519Base)) = 131072 := by decide
  rw [hcap] at hq
  refine (pbytes_truncQ_bind_le hw (Sum.inl (Sum.inl PTag.x25519Base)) e ρ
    (Q := 2205 * (e.eval ρ).length + 19583540) (hq.trans (by omega))
    fun y hy => truncE_pbytes_le_553460 w 32 ρ (pbytes_len_le_14563_of_lay (by
      exact hy.2))).trans (by omega)

theorem kiTX_query_pow8_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.pow8) e) ρ ≤
      exprExtra (pqEMF w) e ρ + 2205 * (e.eval ρ).length + 20137000 := by
  have hq := queryX_pow8_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ)
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.pow8)) = 131072 := by decide
  rw [hcap] at hq
  refine (pbytes_truncQ_bind_le hw (Sum.inl (Sum.inl PTag.pow8)) e ρ
    (Q := 2205 * (e.eval ρ).length + 19583540) (hq.trans (by omega))
    fun y hy => truncE_pbytes_le_553460 w 32 ρ (pbytes_len_le_14563_of_lay (by
      exact hy.2))).trans (by omega)

theorem kiTX_query_sigPkGen_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.sigPkGen) e) ρ ≤
      exprExtra (pqEMF w) e ρ + 2205 * (e.eval ρ).length + 20137000 := by
  have hq := queryX_sigPkGen_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ)
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.sigPkGen)) = 131072 := by decide
  rw [hcap] at hq
  refine (pbytes_truncQ_bind_le hw (Sum.inl (Sum.inl PTag.sigPkGen)) e ρ
    (Q := 2205 * (e.eval ρ).length + 19583540) (hq.trans (by omega))
    fun y hy => truncE_pbytes_le_553460 w 32 ρ (pbytes_len_le_14563_of_lay (by
      exact hy.2))).trans (by omega)

theorem kiTX_query_x25519_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.x25519) e) ρ ≤
      exprExtra (pqEMF w) e ρ +
        2205 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 20174000 := by
  have hq := queryX_x25519_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ).1 (e.eval ρ).2
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.x25519)) = 131072 := by decide
  rw [hcap] at hq
  refine (pbytes_truncQ_bind_le hw (Sum.inl (Sum.inl PTag.x25519)) e ρ
    (Q := 2205 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 19620540)
    (hq.trans (by omega))
    fun y hy => truncE_pbytes_le_553460 w 32 ρ (pbytes_len_le_14563_of_lay (by
      exact hy.2))).trans (by omega)

theorem kiTX_query_x25519Base_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (h : (e.eval ρ).length ≤ 32) :
    kiTX w hw (.query (Sum.inl PTag.x25519Base) e) ρ ≤ exprExtra (pqEMF w) e ρ + 20300000 :=
  (kiTX_query_x25519Base_lin hw hw192 e ρ).trans (by omega)

theorem kiTX_query_pow8_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (h : (e.eval ρ).length ≤ 32) :
    kiTX w hw (.query (Sum.inl PTag.pow8) e) ρ ≤ exprExtra (pqEMF w) e ρ + 20300000 :=
  (kiTX_query_pow8_lin hw hw192 e ρ).trans (by omega)

theorem kiTX_query_sigPkGen_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (h : (e.eval ρ).length ≤ 32) :
    kiTX w hw (.query (Sum.inl PTag.sigPkGen) e) ρ ≤ exprExtra (pqEMF w) e ρ + 20300000 :=
  (kiTX_query_sigPkGen_lin hw hw192 e ρ).trans (by omega)

theorem kiTX_query_x25519_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (h1 : (e.eval ρ).1.length ≤ 32) (h2 : (e.eval ρ).2.length ≤ 32) :
    kiTX w hw (.query (Sum.inl PTag.x25519) e) ρ ≤ exprExtra (pqEMF w) e ρ + 20400000 :=
  (kiTX_query_x25519_lin hw hw192 e ρ).trans (by omega)

theorem kiTX_query_sign_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB m)) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inr (Sum.inl m)) e) ρ ≤
      exprExtra (pqEMF w) e ρ + 2205 * (e.eval ρ).length + 20137000 := by
  have heval := eval_widenPBE m tightWidths.sig hm e ρ
  have hex := exprExtra_widenPBE_le w m tightWidths.sig hm e ρ
  have hq := queryX_sign_lin hw (auSigDdhCapG (2 ^ 15)) tightWidths.sig (e.eval ρ)
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inr (Sum.inl tightWidths.sig)) = 131072 := by
    dsimp only [auSigDdhCapG]; decide
  rw [hcap] at hq
  have hb := pbytes_truncQ_bind_le hw (Sum.inr (Sum.inl tightWidths.sig))
    (widenPBE m tightWidths.sig e) ρ
    (Q := 2205 * (e.eval ρ).length + 19583530)
    (by
      change (pqECNatAuthSigDdhG w hw (2 ^ 15)).queryX (Sum.inr (Sum.inl tightWidths.sig))
        ((widenPBE m tightWidths.sig e).eval ρ) ≤ _
      rw [heval]
      exact hq.trans (by omega))
    fun y hy => truncE_pbytes_le_553460 w 64 ρ (pbytes_len_le_14563_of_lay hy.2)
  exact hb.trans (by
    change exprExtra (pqEMF w) (widenPBE m tightWidths.sig e) ρ +
      (2205 * (e.eval ρ).length + 19583530) + 553460 ≤ _
    omega)

theorem kiTX_query_sigVerify_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (.prod (PB m) (PB 64)))) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl (PTag.sigVerify m)) e) ρ ≤
      exprExtra (pqEMF w) e ρ +
        1107 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) +
        3665000 := by
  have heW := exprExtra_widenSigDom_le w m tightWidths.sig hm e ρ
  have heWval := eval_widenSigDom m tightWidths.sig hm e ρ
  have hq := queryX_sigVerify_lin hw (auSigDdhCapG (2 ^ 15)) tightWidths.sig
    (e.eval ρ).1 (e.eval ρ).2.1 (e.eval ρ).2.2
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl (PTag.sigVerify tightWidths.sig))) = 131072 := by
    dsimp only [auSigDdhCapG]; decide
  rw [hcap] at hq
  refine (exactX_bind_le (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.query (Sum.inl (Sum.inl (PTag.sigVerify tightWidths.sig)))
      (widenSigDom m tightWidths.sig e))
    (.ret (.var .zero)) ρ
    (B₁ := exprExtra (pqEMF w) (widenSigDom m tightWidths.sig e) ρ +
      (1107 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) + 3664990))
    (B₂ := 0) ?_ (fun _ _ => le_rfl)).trans (by omega)
  change exprExtra (pqEMF w) (widenSigDom m tightWidths.sig e) ρ +
    (pqECNatAuthSigDdhG w hw (2 ^ 15)).queryX (Sum.inl (Sum.inl (PTag.sigVerify tightWidths.sig)))
      ((widenSigDom m tightWidths.sig e).eval ρ) ≤ _
  rw [heWval]
  exact Nat.add_le_add_left (hq.trans (by omega)) _

theorem kiTX_query_sigSign_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (.prod (PB m) (PB 64)))) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl (PTag.sigSign m)) e) ρ ≤
      exprExtra (pqEMF w) e ρ +
        2205 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) +
        20212000 := by
  have heW := exprExtra_widenSigDom_le w m tightWidths.sig hm e ρ
  have heWval := eval_widenSigDom m tightWidths.sig hm e ρ
  have hq := queryX_sigSign_lin hw (auSigDdhCapG (2 ^ 15)) tightWidths.sig
    (e.eval ρ).1 (e.eval ρ).2.1 (e.eval ρ).2.2
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl (PTag.sigSign tightWidths.sig))) = 131072 := by
    dsimp only [auSigDdhCapG]; decide
  rw [hcap] at hq
  have hb := pbytes_truncQ_bind_le hw (Sum.inl (Sum.inl (PTag.sigSign tightWidths.sig)))
    (widenSigDom m tightWidths.sig e) ρ
    (Q := 2205 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) + 19658530)
    (by
      change (pqECNatAuthSigDdhG w hw (2 ^ 15)).queryX
        (Sum.inl (Sum.inl (PTag.sigSign tightWidths.sig)))
        ((widenSigDom m tightWidths.sig e).eval ρ) ≤ _
      rw [heWval]; exact hq.trans (by omega))
    fun y hy => truncE_pbytes_le_553460 w 64 ρ (pbytes_len_le_14563_of_lay hy.2)
  exact hb.trans (by omega)

theorem kiTX_query_kemKeyGen_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB 64)) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.kemKeyGen) e) ρ ≤
      exprExtra (pqEMF w) e ρ + 3636 * (e.eval ρ).length + 40980000 := by
  have hq := queryX_kemKeyGen_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ)
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.kemKeyGen)) = 131072 := by decide
  rw [hcap] at hq
  refine (exactX_bind_le (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.query (Sum.inl (Sum.inl PTag.kemKeyGen)) e)
    (.ret (truncE (.prod (PB 1568) (PB 3168)) (.var .zero))) ρ
    (B₁ := exprExtra (pqEMF w) e ρ + (3636 * (e.eval ρ).length + 40426000))
    (B₂ := 554000) ?_ ?_).trans (by omega)
  · exact Nat.add_le_add_left (hq.trans (by omega)) _
  · intro y hy
    have hyA := gsupp_query_inr_subset (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) (Sum.inl (Sum.inl PTag.kemKeyGen)) (e.eval ρ) hy
    have hlen : y.1.length + y.2.length ≤ 14563 :=
      pbytes_pair_len_le_14563_of_lay (by exact hyA.2)
    have hx : exprExtra (pqEMF w)
        (truncE (.prod (PB 1568) (PB 3168)) (.var .zero : Expr pqAtomicOps (.prod (PB 1568) (PB 3168) :: Γ) _))
        (.cons y ρ) = (38 * y.1.length + 66) + (38 * y.2.length + 66) := by
      simp only [truncE, exprExtra, Expr.eval, pqEMF_opX_pbytesTakeK, Nat.zero_add]; rfl
    change exprExtra (pqEMF w) (truncE (.prod (PB 1568) (PB 3168)) (.var .zero)) (.cons y ρ) ≤ 554000
    rw [hx]; omega

theorem kiTX_query_kemEncaps_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB 1568) (PB 32))) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.kemEncaps) e) ρ ≤
      exprExtra (pqEMF w) e ρ +
        3951 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 45606000 := by
  have hq := queryX_kemEncaps_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ).1 (e.eval ρ).2
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.kemEncaps)) = 131072 := by decide
  rw [hcap] at hq
  refine (exactX_bind_le (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.query (Sum.inl (Sum.inl PTag.kemEncaps)) e)
    (.ret (truncE (.opt (.prod (PB 32) (PB 1568))) (.var .zero))) ρ
    (B₁ := exprExtra (pqEMF w) e ρ +
      (3951 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 45052000))
    (B₂ := 554000) ?_ ?_).trans (by omega)
  · exact Nat.add_le_add_left (hq.trans (by omega)) _
  · intro y hy
    have hyA := gsupp_query_inr_subset (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) (Sum.inl (Sum.inl PTag.kemEncaps)) (e.eval ρ) hy
    cases y with
    | none => exact Nat.zero_le _
    | some p =>
      have h1 : (layEnc (sEnc (S := pqAtomicSig))
          (.opt (.prod
            (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
            (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 1568)))
          (some p)).length ≤ keyIndAnsCap := hyA.2
      have h1' : (layEnc (sEnc (S := pqAtomicSig))
          (.prod
            (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
            (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 1568))
          p).length ≤ keyIndAnsCap := by
        rw [layEnc, List.length_cons] at h1
        exact Nat.le_trans (Nat.le_succ _) h1
      have hlen := pbytes_pair_len_le_14563_of_lay h1'
      change exprExtra (pqEMF w)
        (truncE (.opt (.prod (PB 32) (PB 1568))) (.var .zero)) (.cons (some p) ρ) ≤ 554000
      have hx : exprExtra (pqEMF w)
          (truncE (.opt (.prod (PB 32) (PB 1568))) (.var .zero)) (.cons (some p) ρ) =
          (38 * p.1.length + 66) + (38 * p.2.length + 66) := by
        simp only [truncE, exprExtra, Expr.eval, Option.elim, Env.get,
          pqEMF_opX_pbytesTakeK, Nat.zero_add]
      rw [hx]; omega

theorem kiTX_query_kemDecaps_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB 3168) (PB 1568))) (ρ : Env Γ) :
    kiTX w hw (.query (Sum.inl PTag.kemDecaps) e) ρ ≤
      exprExtra (pqEMF w) e ρ +
        2520 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 24763000 := by
  have hq := queryX_kemDecaps_lin hw (auSigDdhCapG (2 ^ 15)) (e.eval ρ).1 (e.eval ρ).2
  have hcap : auSigDdhCapG (2 ^ 15) (Sum.inl (Sum.inl PTag.kemDecaps)) = 131072 := by decide
  rw [hcap] at hq
  refine (exactX_bind_le (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
    (.query (Sum.inl (Sum.inl PTag.kemDecaps)) e)
    (.ret (truncE (.opt (PB 32)) (.var .zero))) ρ
    (B₁ := exprExtra (pqEMF w) e ρ +
      (2520 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 24209000))
    (B₂ := 554000) ?_ ?_).trans (by omega)
  · exact Nat.add_le_add_left (hq.trans (by omega)) _
  · intro y hy
    have hyA := gsupp_query_inr_subset (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) (Sum.inl (Sum.inl PTag.kemDecaps)) (e.eval ρ) hy
    cases y with
    | none => exact Nat.zero_le _
    | some ss =>
      have h1 : (layEnc (sEnc (S := pqAtomicSig))
          (.opt (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32))
          (some ss)).length ≤ keyIndAnsCap := hyA.2
      have h1' : (layEnc (sEnc (S := pqAtomicSig))
          (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
          ss).length ≤ keyIndAnsCap := by
        rw [layEnc, List.length_cons] at h1
        exact Nat.le_trans (Nat.le_succ _) h1
      have hlen := pbytes_len_le_14563_of_lay h1'
      change exprExtra (pqEMF w) (truncE (.opt (PB 32)) (.var .zero)) (.cons (some ss) ρ) ≤ 554000
      have hx : exprExtra (pqEMF w)
          (truncE (.opt (PB 32)) (.var .zero)) (.cons (some ss) ρ) =
          38 * ss.length + 66 := by
        simp only [truncE, exprExtra, Expr.eval, Option.elim, Env.get,
          pqEMF_opX_pbytesTakeK, Nat.zero_add]
      rw [hx]; omega

/-! ## 5. AVL table search / insert & sampler `kiTX` bounds -/

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlPathItemTy avlShapeTy)

/-- `avlRebalanceStepE` uses **ZERO `AtomicPureOp`s**, so its `exprExtra` is literally **`0`**. -/
theorem avlRebalanceStepE_noOp {Γ : List (Ty pqAtomicSig)} :
    exprOpsB (fun _ => false)
      (avlRebalanceStepE
        (.v0 : Expr pqAtomicOps (avlPathItemTy :: .prod .nat (.tbl avlShapeTy) :: Γ) avlPathItemTy)
        (.v1 : Expr pqAtomicOps (avlPathItemTy :: .prod .nat (.tbl avlShapeTy) :: Γ)
          (.prod .nat (.tbl avlShapeTy)))) = true :=
  rfl

/-- `avlInsertAtPathC` executes ZERO `AtomicPureOp`s and ZERO oracle queries: its `exactX` is
**at most** the sum of `exprExtra` of its four input expressions! -/
theorem kiTX_avlInsertAtPathC_le {w : ℕ} (hw : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K)
    (valE : Expr pqAtomicOps Γ V) (ρ : Env Γ) :
    kiTX w hw (avlInsertAtPathC cap tblE pathE keyE valE) ρ ≤
      exprExtra (pqEMF w) tblE ρ + exprExtra (pqEMF w) pathE ρ +
        exprExtra (pqEMF w) keyE ρ + exprExtra (pqEMF w) valE ρ := by
  unfold avlInsertAtPathC
  rw [kiTX_bind_ret]
  simp only [exprExtra]
  rw [kiTX_bind_ret]
  simp only [exprExtra]
  have htail : ∀ (Γ2 : List (Ty pqAtomicSig))
      (ρ2 : Env (.prod .nat (.prod (.tbl (.prod K V)) (.prod (.tbl avlShapeTy) (.list avlPathItemTy))) :: Γ2)),
      kiTX w hw
        (.bind (.foldM (avlHeightCap cap) (.snd (.snd (.snd .v0)))
            (.pair (.fst .v0) (.fst (.snd (.snd .v0))))
            (.ret (avlRebalanceStepE .v0 .v1)))
          (.ret (.pair (.fst .v0) (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.snd .v0)))))) ρ2 = 0 := by
    intro Γ2 ρ2
    apply Nat.eq_zero_of_le_zero
    refine (kiTX_bind_le hw _ _ ρ2 (B₁ := 0) (B₂ := 0) ?_ (fun _ _ => le_rfl)).trans (by omega)
    refine (kiTX_foldM_le hw (avlHeightCap cap) _ _ _ ρ2 (B := 0) fun x _ acc => ?_).trans
      (by simp [exprExtra, Expr.v0])
    change exprExtra (pqEMF w) (avlRebalanceStepE .v0 .v1) (.cons x (.cons acc ρ2)) ≤ 0
    rw [exprExtra_eq_zero_of_noOp (pqEMF w) _ avlRebalanceStepE_noOp _]
  rw [htail]
  simp only [Expr.v0,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.mkShapeNodeE,
    exprExtra, Nat.add_zero]
  omega

/-- Exact tight `avlSearchB192C` bound: `≤ exprExtra tblE + exprExtra keyE +
(2 * bits cap) * (63 * |key| + 86) + 139 * (|key| / w + 1)`! -/
theorem kiTX_avlSearchB192C_le {w : ℕ} (hw : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.base (.bytes ⟨192, by decide⟩)) V))
    (keyE : Expr pqAtomicOps Γ (.base (.bytes ⟨192, by decide⟩))) (ρ : Env Γ) :
    kiTX w hw (avlSearchB192C cap tblE keyE) ρ ≤
      exprExtra (pqEMF w) tblE ρ + exprExtra (pqEMF w) keyE ρ +
        avlHeightCap cap * (63 * (keyE.eval ρ).length + 86) +
        139 * ((keyE.eval ρ).length / w + 1) := by
  unfold avlSearchB192C
  rw [kiTX_bind_ret]
  simp only [exprExtra]
  refine (Nat.add_le_add_left (kiTX_bind_le hw _ _ _
    (B₁ := avlHeightCap cap * (63 * (keyE.eval ρ).length + 86))
    (B₂ := 139 * ((keyE.eval ρ).length / w + 1)) ?_ ?_) _).trans (by omega)
  · refine (kiTX_iter_le hw (avlHeightCap cap) _ _ _ (B := 63 * (keyE.eval ρ).length + 86) fun a => ?_).trans
      (by simp [exprExtra, Expr.v0])
    rw [kiTX_ite]
    simp only [exprExtra, Expr.v0, Nat.add_zero, Nat.zero_add]
    by_cases hcur : (a.1 == 0) = true
    · change (if (a.1 == 0) = true then _ else _) ≤ _
      simp only [hcur]
      exact Nat.zero_le _
    · change (if (a.1 == 0) = true then _ else _) ≤ _
      simp only [hcur, Bool.false_eq_true, ↓reduceIte]
      simp only [kiTX_ret, exprExtra, Expr.eval, Env.get, Expr.v1, Expr.v2,
        Nat.max_self, Nat.add_zero, Nat.zero_add]
      have hlt := pqEMF_opX_bytesLtOp_le w 192 192 (keyE.eval ρ)
        ((tblE.eval ρ).2.2.1 a.1).1
      have hmin : min (keyE.eval ρ).length ((tblE.eval ρ).2.2.1 a.1).1.length ≤
          (keyE.eval ρ).length := Nat.min_le_left _ _
      exact hlt.trans (by omega)
  · intro res _
    simp only [kiTX_ret, exprExtra, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
    have heq := pqEMF_opX_bytesEq_le w 192 192 (keyE.eval ρ)
      ((tblE.eval ρ).2.2.1 res.2.1).1
    have hmin : min (keyE.eval ρ).length ((tblE.eval ρ).2.2.1 res.2.1).1.length ≤
        (keyE.eval ρ).length := Nat.min_le_left _ _
    have hdiv := Nat.div_le_div_right (c := w) hmin
    have h1 : (pqEMF w).opX (.bytesEq 192 192)
        (keyE.eval ρ, ((tblE.eval ρ).2.2.1 res.2.1).1) ≤
        139 * ((keyE.eval ρ).length / w + 1) :=
      heq.trans (Nat.mul_le_mul_left 139 (Nat.add_le_add_right hdiv 1))
    simp only [Nat.add_zero, Nat.zero_add, Nat.max_self, Nat.zero_max]
    exact h1

/-- `samplePbytes32C` executes `bv256` sample (`≤ 6`) + `bv256ToPbytes32` (`1436`) = **`≤ 1442`**. -/
theorem kiTX_samplePbytes32C_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    kiTX w hw (samplePbytes32C (I := pqSigAndDdhIface) rfl) ρ ≤ 1442 := by
  unfold samplePbytes32C
  refine (kiTX_bind_le hw _ _ _ (B₁ := 6) (B₂ := 1436) ?_ ?_).trans (by decide)
  · exact (kiTX_sample_le hw _ _ ρ).trans (by simp [exprExtra])
  · intro x _
    change exprExtra (pqEMF w) (.op ReductionDsl.AtomicPureOp.bv256ToPbytes32 (.var .zero)) (.cons x ρ) ≤ 1436
    simp [exprExtra, pqEMF_opX_bv256ToPbytes32]

/-! ## 6. `kiTSupp` support-length (`DeclLe`) extraction lemmas -/

private theorem mem_gsupp_truncQ_declLe {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ)
    {y : t.denote}
    (hy : y ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) (wireEval (reSampC (pqBaseSampFn w hw) (truncQ c)) ρ)) :
    DeclLe t y := by
  have hy' : y ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) (kiNRAns keyIndAnsCap)
      (wireEval (reSampC (pqBaseSampFn w hw) c) ρ >>=
        fun x => pure ((truncE t (.var .zero)).eval (.cons x ρ))) := hy
  obtain ⟨x, _, hpy⟩ := mem_gsupp_bind hy'
  have heq := mem_gsupp_pure hpy
  subst heq
  rw [truncE_eval_eq_truncVal t (.var .zero) (.cons x ρ)]
  exact declLe_truncVal t x

/-- Every query output in `kiTSupp` of a `PTag` query satisfies `DeclLe` (exact truncation!). -/
theorem mem_kiTSupp_query_ptag_declLe {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    (pt : PTag) (e : Expr pqAtomicOps Γ (pqSigAndDdhIface.dom (Sum.inl pt)))
    (ρ : Env Γ) {y : (pqSigAndDdhIface.cod (Sum.inl pt)).denote}
    (hy : y ∈ kiTSupp w hw (.query (Sum.inl pt) e) ρ) :
    DeclLe (pqSigAndDdhIface.cod (Sum.inl pt)) y :=
  mem_gsupp_truncQ_declLe hw _ ρ hy

/-- Every `sign` query output in `kiTSupp` has length `≤ 64`. -/
theorem mem_kiTSupp_query_sign_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    (m : ℕ+) (e : Expr pqAtomicOps Γ (PB m)) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiTSupp w hw (.query (Sum.inr (Sum.inl m)) e) ρ) :
    y.length ≤ 64 :=
  mem_gsupp_truncQ_declLe hw _ ρ hy

theorem mem_kiTSupp_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiTSupp w hw (.ret e) ρ) : y = e.eval ρ :=
  mem_gsupp_pure hy

theorem mem_kiTSupp_bind {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (k : Comp pqAtomicOps pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ) {y : u.denote}
    (hy : y ∈ kiTSupp w hw (.bind c k) ρ) :
    ∃ x ∈ kiTSupp w hw c ρ, y ∈ kiTSupp w hw k (.cons x ρ) :=
  mem_gsupp_bind hy

theorem mem_kiTSupp_samplePbytes32C_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiTSupp w hw (samplePbytes32C (I := pqSigAndDdhIface) rfl) ρ) :
    y.length = 32 := by
  unfold samplePbytes32C at hy
  obtain ⟨x, _, hpy⟩ := mem_kiTSupp_bind hw _ _ ρ hy
  have hret := mem_kiTSupp_ret hw _ _ hpy
  subst hret
  change (ReductionDsl.AtomicPureOp.eval 0 Empty .bv256ToPbytes32 x).length = 32
  dsimp only [ReductionDsl.AtomicPureOp.eval]
  simp [_root_.SignalPqxdh.word256ToBytes]

theorem mem_kiTSupp_runAt1 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (c : Comp pqAtomicOps pqSigAndDdhIface [A] R) (ρ : Env Γ)
    {y : R.denote}
    (hy : y ∈ kiTSupp w hw (runAt1 aE c) ρ) :
    y ∈ kiTSupp w hw c (.cons (aE.eval ρ) .nil) := by
  unfold runAt1 at hy
  obtain ⟨a, ha, hc⟩ := mem_kiTSupp_bind hw _ _ ρ hy
  have hae := mem_kiTSupp_ret hw _ _ ha
  subst hae
  rwa [kiTSupp_compRename hw c _ (.cons (aE.eval ρ) .nil) _ (fun v => by
    cases v with | zero => rfl | succ v => nomatch v)] at hc

theorem mem_kiTSupp_runAt2 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqSigAndDdhIface [A, B] R) (ρ : Env Γ) {y : R.denote}
    (hy : y ∈ kiTSupp w hw (runAt2 aE bE c) ρ) :
    y ∈ kiTSupp w hw c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  unfold runAt2 at hy
  obtain ⟨b, hb, h1⟩ := mem_kiTSupp_bind hw _ _ ρ hy
  have hbe := mem_kiTSupp_ret hw _ _ hb; subst hbe
  obtain ⟨a, ha, hc⟩ := mem_kiTSupp_bind hw _ _ _ h1
  have hae := mem_kiTSupp_ret hw _ _ ha
  rw [exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)] at hae
  subst hae
  rwa [kiTSupp_compRename hw c _ (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) _ (fun v => by
    cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)] at hc

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
