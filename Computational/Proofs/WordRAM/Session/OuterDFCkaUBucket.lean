/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import ckaDFCompilePureAuxRed_* and adaptQDFVal / adaptRDFVal appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaSrcSig appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import liftReE / liftReC appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen, hooksCKABucketParPaperC, ckaStartRecvBucketParPaperAnsE, validGuessBucketParPaperE appear in exported signatures

/-!
# Stage-2 `(tL, par)` Bucket `B_cka_u` `SessOK` Core (`OuterDFCkaUBucket`, `#57` / `SESS-ODF-7`)

**Not trusted.** Isolated `#57`-specific `SessOK` layer for
`CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProgGen` (`B_cka_u`), built cleanly on top of
`OuterDFPrngLiftE` (`78b5027fe1`), `OuterDFCkaQueryCerts` (`30735a2e3b`), and
`OuterDFCkaDFAdapters` (`4dbd808798`), with **zero duplication** of shared `CKAOp` macro certs
(`OuterDFPrngOps`) or shared `Engine` handlers (`OuterDFEngineSOK`):

* **§0. Leak-guess bounds & `noOp` expression fast-path:** `admissibleLastLeakGuesses_some_add_le`,
  pure `isNoOpE` `LiftQFree` + `exprWork = 0` bridge through `compilePureAuxExpr`.
* **§1. Bucket admissibility:** `0`-work `SessOK` for `validGuessBucketParPaperE Δbucket tL par`
  (`bucketParPaperAuthCfgEC.injectFullE`), `challOKE`, and `challMsgE`.
* **§2. Closed `finish` arm (`cAuthOKE` / `redCKAAuthDFPaperBucketProgGen.finish`):** **zero**
  dynamic work (`0 ≤ outerDFXF = 2 ^ 25`), zero oracle queries, zero `ckaOpMacro` calls.
* **§3. `ckaStartRecvBucketParPaperAnsE` & `hooksCKABucketParPaperC.startRecv`:** the single
  `#57`-unique CKA hook, parametric in a 4-op `StartRecvOpCerts` record (`eqT`, `ckaReceive`,
  `prngUp`, `fsInitReceiver`), with bound `BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR)`
  (reflecting meta-level `let` inlining in `rdslExpr`) and exact receiver-state postcondition tracking `RsInitPost`.
* **§4. `init` wrapper:** `0`-overhead wrapper from `initCKAEStateC` to `(es, none)`.
* **§5. Pure `Engine` `isNoOpE` `finish`/witness examples** at Regime A (`w = 64, q = 138`) and
  Regime B (`w = 192, q = 2 ^ 30`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaIface)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Engine (cAuthOKE cCanonE cGsTy esG)
open CryptoGames.SM.Construction (bucketParPaperAuthCfgEC ckaBucketEsTy ckaEsTy ckaHsTy
  ckaStartRecvBucketParPaperAnsE ckaVpTy hooksCKABucketParPaperC initCKAEStateC
  redCKAAuthDFPaperBucketProgGen validGuessBucketParPaperE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig ckaStT ckaTargetIface fsRecvStT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (ckaDFCompilePureAuxRed_finish_sessOK
  sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_ret_eq liftReE_and liftReE_bool liftReE_callPureMacroAux liftReE_caseOpt liftReE_eqN
  liftReE_fst liftReE_ite liftReE_letE liftReE_modK liftReE_nat liftReE_none liftReE_not
  liftReE_of_qFree liftReE_pair liftReE_snd liftReE_some liftReE_tget liftReE_unit liftReE_var)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-- Canonical `ckaIface` matching `ckaPureAuxBundle` (`B_cka` / `B_cka_u`). -/
@[expose, reducible] def ckaSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

/-! ## §0. Leak-guess bounds & `noOp` expression fast-path -/

section Bounds

/-- Every `some l ∈ admissibleLastLeakGuesses Δ tMax` satisfies `l + Δ ≤ tMax`. -/
theorem admissibleLastLeakGuesses_some_add_le {Δ tMax l : ℕ}
    (h : some l ∈ admissibleLastLeakGuesses Δ tMax) : l + Δ ≤ tMax := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    reduceCtorEq, false_or] at h
  obtain ⟨k, hk, hEq⟩ := h
  injection hEq with hkl
  subst hkl
  omega

/-- Convenience `Fits w k` from `k ≤ 16` and `64 ≤ w`. -/
theorem fits_small {w k : ℕ} (hw64 : 64 ≤ w) (hk : k ≤ 16) : Fits w k := by
  change k < 2 ^ w
  exact lt_of_le_of_lt hk (lt_of_lt_of_le (by norm_num : 16 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64))

/-- Structural predicate: source `Expr` contains NO `.op` nodes (`O'`-polymorphic). -/
@[expose] def isNoOpE {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op _ _ => False
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => isNoOpE a ∧ isNoOpE b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => isNoOpE a
  | _, _, .ite c a b => isNoOpE c ∧ isNoOpE a ∧ isNoOpE b
  | _, _, .caseOpt e n s => isNoOpE e ∧ isNoOpE n ∧ isNoOpE s
  | _, _, .caseSum e l r => isNoOpE e ∧ isNoOpE l ∧ isNoOpE r
  | _, _, .letE e b => isNoOpE e ∧ isNoOpE b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => isNoOpE l ∧ isNoOpE p
  | _, _, .foldrB _ l z f => isNoOpE l ∧ isNoOpE z ∧ isNoOpE f
  | _, _, .tset m i a => isNoOpE m ∧ isNoOpE i ∧ isNoOpE a

theorem liftQFree_compilePureAuxExpr_of_noOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t), isNoOpE e →
      LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      have ha := liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M a h.1
      have hb := liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M b h.2
      simp only [LiftQFree, compilePureAuxExpr, liftReX, inlOpsE, qFree, Bool.and_eq_true] at ha hb ⊢
      exact ⟨ha, hb⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h => by
      have hc := liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M c h.1
      have ha := liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M a h.2.1
      have hb := liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M b h.2.2
      simp only [LiftQFree, compilePureAuxExpr, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hc ha hb ⊢
      exact ⟨⟨hc, ha⟩, hb⟩

private theorem loopX_eq_zero {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) (hf : ∀ x ∈ xs.take K, f x = 0) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K xs f = 0 := by
  unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
  exact List.sum_eq_zero fun n hn => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact hf x hx

private theorem foldrX_eq_zero {α β : Type} (F : α → β → β) (G : α → β → ℕ) (hG : ∀ y b, G y b = 0) :
    ∀ (ys : List α) (acc : β),
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX F G ys acc = 0
  | [], _ => rfl
  | y :: ys, acc => by
      change G y _ + _ = 0
      rw [hG, foldrX_eq_zero F G hG ys acc]

theorem exprWork_compilePureAuxExpr_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW : (o : O₂.Op) → (O₂.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t), isNoOpE e →
      ∀ ρ : Env (mapCtx M.fSort auxT Γ), exprWork opW (compilePureAuxExpr M e) ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprWork_compilePureAuxExpr_of_noOp M opW a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ
  | _, _, .eqN a b, h, ρ | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ
  | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ | _, _, .appendL _ a b, h, ρ
  | _, _, .tget a b, h, ρ => by
      change exprWork opW _ ρ + exprWork opW _ ρ = 0
      rw [exprWork_compilePureAuxExpr_of_noOp M opW a h.1 ρ, exprWork_compilePureAuxExpr_of_noOp M opW b h.2 ρ]
  | _, _, .letE e b, h, ρ => by
      change exprWork opW _ ρ + exprWork opW _ _ = 0
      rw [exprWork_compilePureAuxExpr_of_noOp M opW e h.1 ρ, exprWork_compilePureAuxExpr_of_noOp M opW b h.2 _]
  | _, _, .ite c a b, h, ρ => by
      simp only [compilePureAuxExpr, exprWork, exprWork_compilePureAuxExpr_of_noOp M opW c h.1 ρ,
        exprWork_compilePureAuxExpr_of_noOp M opW a h.2.1 ρ,
        exprWork_compilePureAuxExpr_of_noOp M opW b h.2.2 ρ, Nat.max_self, Nat.add_zero]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compilePureAuxExpr, exprWork, exprWork_compilePureAuxExpr_of_noOp M opW e h.1 ρ, Nat.zero_add]
      cases (compilePureAuxExpr M e).eval ρ with
      | none => exact exprWork_compilePureAuxExpr_of_noOp M opW n h.2.1 ρ
      | some x => exact exprWork_compilePureAuxExpr_of_noOp M opW s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compilePureAuxExpr, exprWork, exprWork_compilePureAuxExpr_of_noOp M opW e h.1 ρ, Nat.zero_add]
      cases (compilePureAuxExpr M e).eval ρ with
      | inl x => exact exprWork_compilePureAuxExpr_of_noOp M opW l h.2.1 (.cons x ρ)
      | inr y => exact exprWork_compilePureAuxExpr_of_noOp M opW r h.2.2 (.cons y ρ)
  | _, _, .findB K l p, h, ρ | _, _, .anyB K l p, h, ρ | _, _, .mapB K l p, h, ρ => by
      simp only [compilePureAuxExpr, exprWork, exprWork_compilePureAuxExpr_of_noOp M opW l h.1 ρ, Nat.zero_add]
      exact loopX_eq_zero K _ _ fun x _ => exprWork_compilePureAuxExpr_of_noOp M opW p h.2 (.cons x ρ)
  | _, _, .foldrB K l z f, h, ρ => by
      simp only [compilePureAuxExpr, exprWork, exprWork_compilePureAuxExpr_of_noOp M opW l h.1 ρ,
        exprWork_compilePureAuxExpr_of_noOp M opW z h.2.1 ρ, Nat.add_zero, Nat.zero_add]
      exact foldrX_eq_zero _ _ (fun y acc =>
        exprWork_compilePureAuxExpr_of_noOp M opW f h.2.2 (.cons y (.cons acc ρ))) _ _
  | _, _, .tset m i a, h, ρ => by
      simp only [compilePureAuxExpr, exprWork, exprWork_compilePureAuxExpr_of_noOp M opW m h.1 ρ,
        exprWork_compilePureAuxExpr_of_noOp M opW i h.2.1 ρ,
        exprWork_compilePureAuxExpr_of_noOp M opW a h.2.2 ρ]

/-- **Generic zero-work `SessOK` certificate for any `.op`-free compiled expression.** -/
theorem liftReE_compilePureAuxExpr_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (hno : isNoOpE e) {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
      (fun ρ y => y = (compilePureAuxExpr M e).eval ρ) 0 :=
  liftReE_of_qFree (compilePureAuxExpr M e)
    (liftQFree_compilePureAuxExpr_of_noOp C K Dh encPt encT decT lam M e hno) hfits (fun _ _ _ => rfl)
    (fun ρ _ _ => (exprWork_compilePureAuxExpr_of_noOp M _ e hno ρ).le)

end Bounds

/-! ## §1. `validGuessBucketParPaperE` & `bucketParPaperAuthCfgEC` (`0` dynamic work) -/

section BucketPred

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "SOKaw" => SessOK w (aEnc ℓ Pt) A Wd
local notation "SOKw" => SessOK w (aEnc ℓ Pt)

/-- **`validGuessBucketParPaperE` (`0` extra work!)** over any lifted `tE` (`qFree`-agnostic!). -/
theorem validGuessBucketParPaperE_sessOK
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (hw64 : 64 ≤ w) (Δbucket : ℕ) (hΔ : Fits w Δbucket) (tL : Option ℕ)
    (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δbucket))
    (par : Bool) {Γ : List (Ty S₁)} {tE : Expr O₁ Γ .nat} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qt : Env (mapCtx M.fSort auxT Γ) → ℕ → Prop} {Bt : ℕ} (htE : SOKaw P (lRE0 (compilePureAuxExpr M tE)) Qt Bt) :
    SOKaw P (lRE0 (compilePureAuxExpr M (validGuessBucketParPaperE Δbucket tL par tE)))
      (fun _ _ => True) (Bt + Bt) := by
  have h1 : Fits w 1 := fits_small hw64 (by norm_num)
  have h2 : Fits w 2 := fits_small hw64 (by norm_num)
  have hOpt : SOKaw P (lRE0 (compilePureAuxExpr M (CryptoGames.SM.Engine.optNatLit tL)))
      (fun _ o => o = tL) 0 := by
    cases tL with
    | none => exact liftReE_none P
    | some l =>
        exact (liftReE_some (liftReE_nat P l (htL l rfl).1)).conseq
          (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl
  have hPair : SOKaw P (lRE0 (.pair (compilePureAuxExpr M (CryptoGames.SM.Engine.optNatLit tL))
          (compilePureAuxExpr M tE)))
      (fun _ p => p.1 = tL) Bt :=
    (liftReE_pair hOpt htE).conseq (fun _ h => h) (fun _ _ _ h => h.1) (Nat.zero_add Bt).le
  have hBody : SOKaw
      (fun ρ' : Env ((.prod (.opt .nat) .nat) :: mapCtx M.fSort auxT Γ) =>
        P (envTl ρ') ∧ (envHd ρ').1 = tL)
      (lRE0 (compilePureAuxExpr M (Expr.caseOpt (O := O₁) (.fst .v0) (.bool true)
            (CryptoGames.SM.leN (.add .v0 (.nat Δbucket)) (.snd .v1)))))
      (fun _ _ => True) 0 := by
    refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
    · intro ρ' hp _
      rcases ρ' with _ | ⟨⟨o, n⟩, ρ⟩
      have ho : o = tL := hp.2
      rw [ho]
      refine ⟨trivial, ?_⟩
      cases tL with
      | none => trivial
      | some l => exact ⟨trivial, ⟨trivial, hΔ, (htL l rfl).2⟩⟩
    · intro ρ' _ _
      rcases ρ' with _ | ⟨⟨o, n⟩, ρ⟩
      cases o <;> rfl
  have hL : SOKaw P (lRE0 (compilePureAuxExpr M (CryptoGames.SM.healedByE
          (CryptoGames.SM.Engine.optNatLit tL) Δbucket tE)))
      (fun _ _ => True) Bt :=
    (liftReE_letE (Qb := fun _ _ => True) hPair hBody) <~T (Nat.add_zero Bt).le
  have hSender : SOKaw P (lRE0 (compilePureAuxExpr M (CryptoGames.SM.senderOfE tE))) (fun _ _ => True) Bt :=
    (liftReE_not (liftReE_eqN (liftReE_modK 2 h2 htE) (liftReE_nat P 1 h1))) <~T (Nat.add_zero Bt).le
  have hNotSender : SOKaw P (lRE0 (.not (compilePureAuxExpr M (CryptoGames.SM.senderOfE tE))))
      (fun _ _ => True) Bt :=
    (liftReE_not hSender) <~T le_rfl
  have hR : SOKaw P (lRE0 (.ite (.bool par) (compilePureAuxExpr M (CryptoGames.SM.senderOfE tE))
          (.not (compilePureAuxExpr M (CryptoGames.SM.senderOfE tE)))))
      (fun _ _ => True) Bt :=
    (liftReE_ite (liftReE_bool P par) hSender hNotSender) <~T (Nat.zero_add Bt).le
  exact (liftReE_and hL hR) <~T le_rfl

end BucketPred

/-! ## §2. Closed `0`-work `cAuthOKE` & `redCKAAuthDFPaperBucketProgGen.finish` -/

section Finish

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem exprFitsW_cCanonE {O₁ : Ops (ckaSrcSig ℓ Pt)} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    {auxT : Ty (sSig)} (M : PureAuxBundle (ckaSrcSig ℓ Pt) (sSig) O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (L : ℕ) (hL : Fits w L) {vpT : Ty (ckaSrcSig ℓ Pt)}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (tE : Expr O₁ Γ .nat) (sE : Expr O₁ Γ (cGsTy vpT))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (htF : exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ)
    (hsF : exprFitsW w (sEnc) (compilePureAuxExpr M sE) ρ) :
    exprFitsW w (sEnc) (compilePureAuxExpr M (cCanonE L tE sE)) ρ := by
  refine ⟨⟨htF, hsF⟩, hL, trivial, trivial, fun _ _ _ => ?_⟩
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  split
  · refine ⟨trivial, ?_⟩
    split
    · trivial
    · refine ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ?_⟩⟩
      split <;> trivial
  · trivial

private theorem exprFitsW_cAuthOKE_gen {O₁ : Ops (ckaSrcSig ℓ Pt)} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    {auxT : Ty (sSig)} (M : PureAuxBundle (ckaSrcSig ℓ Pt) (sSig) O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (hw64 : 64 ≤ w) (L Δ : ℕ) (hL : Fits w L) (hΔ : Fits w Δ)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δ))
    {vpT : Ty (ckaSrcSig ℓ Pt)} {Γ : List (Ty (ckaSrcSig ℓ Pt))} (tE : Expr O₁ Γ .nat) (sE : Expr O₁ Γ (cGsTy vpT))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (htF : exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ)
    (hsF : exprFitsW w (sEnc) (compilePureAuxExpr M sE) ρ) : exprFitsW w (sEnc) (compilePureAuxExpr M
        (cAuthOKE L Δ (CryptoGames.SM.Engine.optNatLit tL) tE sE)) ρ := by
  have h1 : Fits w 1 := fits_small hw64 (by norm_num)
  have h2 : Fits w 2 := fits_small hw64 (by norm_num)
  have htL_f : exprFitsW w (sEnc) (compilePureAuxExpr M (CryptoGames.SM.Engine.optNatLit (Γ' := Γ) tL)) ρ := by
    cases tL with
    | none => exact trivial
    | some l => exact (htL l rfl).1
  refine ⟨⟨htL_f, htF, hsF⟩, ?_⟩
  -- Inside letE (tL0, t0, s0): validGuessE && optNatEqE && leaksOK && corrsOK
  have hVal : exprFitsW w (sEnc) (compilePureAuxExpr M (CryptoGames.SM.validGuessE Δ (.fst .v0) (.fst (.snd .v0))))
      (.cons (tL, (compilePureAuxExpr M tE).eval ρ, (compilePureAuxExpr M sE).eval ρ) ρ) := by
    refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
    cases tL with
    | none => exact trivial
    | some l => exact ⟨trivial, ⟨trivial, hΔ, (htL l rfl).2⟩⟩
  have hOpt : exprFitsW w (sEnc) (compilePureAuxExpr M (CryptoGames.SM.optNatEqE
        (cCanonE L (.fst (.snd .v0)) (.snd (.snd .v0))) (.fst .v0)))
      (.cons (tL, (compilePureAuxExpr M tE).eval ρ, (compilePureAuxExpr M sE).eval ρ) ρ) := by
    refine ⟨⟨exprFitsW_cCanonE M L hL _ _ _ trivial trivial, trivial⟩, trivial, ?_⟩
    split <;> (refine ⟨trivial, ?_⟩; split <;> trivial)
  have hLeaks : exprFitsW w (sEnc)
      (compilePureAuxExpr M (.not (.anyB L (CryptoGames.SM.Engine.cGsLeaks (.snd (.snd .v0)))
        (.and (CryptoGames.SM.ltOptE (.fst .v1) .v0) (.lt .v0 (.fst (.snd .v1)))))))
      (.cons (tL, (compilePureAuxExpr M tE).eval ρ, (compilePureAuxExpr M sE).eval ρ) ρ) := by
    refine ⟨hL, trivial, fun _ _ => ⟨⟨⟨trivial, trivial⟩, trivial, ?_⟩, trivial, trivial⟩⟩
    cases tL <;> trivial
  have hCorrs : exprFitsW w (sEnc)
      (compilePureAuxExpr M (.not (.anyB L (CryptoGames.SM.Engine.cGsCorrs (.snd (.snd .v0)))
        (.and (CryptoGames.SM.boolEq (.fst .v0) (CryptoGames.SM.receiverOfE (.fst (.snd .v1))))
          (CryptoGames.SM.ltOptE (.fst .v1) (.snd .v0))))))
      (.cons (tL, (compilePureAuxExpr M tE).eval ρ, (compilePureAuxExpr M sE).eval ρ) ρ) := by
    refine ⟨hL, trivial, fun _ _ => ⟨⟨trivial, ?_⟩, ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩⟩
    · split <;> exact ⟨⟨h2, trivial⟩, h1⟩
    · cases tL <;> trivial
  cases tL with
  | none => exact ⟨⟨⟨hVal, hOpt⟩, hLeaks⟩, hCorrs⟩
  | some l => exact ⟨⟨⟨hVal, hOpt⟩, hLeaks⟩, hCorrs⟩

/-- **`cAuthOKE L Δ (optNatLit tL) tE sE` (`0` work, completely pure!).** -/
theorem cAuthOKE_sessOK {O₁ : Ops (ckaSrcSig ℓ Pt)} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (sSig) O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (hw64 : 64 ≤ w) (L Δ : ℕ) (hL : Fits w L) (hΔ : Fits w Δ)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δ))
    {vpT : Ty (ckaSrcSig ℓ Pt)} {Γ : List (Ty (ckaSrcSig ℓ Pt))} (tE : Expr O₁ Γ .nat) (sE : Expr O₁ Γ (cGsTy vpT))
    (hnoT : isNoOpE tE) (hnoS : isNoOpE sE) (P : Env (mapCtx M.fSort auxT Γ) → Prop)
    (htF : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ)
    (hsF : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M sE) ρ) :
    SessOK w (sEnc) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M
          (cAuthOKE L Δ (CryptoGames.SM.Engine.optNatLit tL) tE sE)))
      (fun _ _ => True) 0 := by
  have hno : isNoOpE (cAuthOKE (O' := O₁) L Δ (CryptoGames.SM.Engine.optNatLit tL) tE sE) := by
    cases tL <;> simp only [cAuthOKE, cCanonE, CryptoGames.SM.Engine.optNatLit,
      CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs,
      CryptoGames.SM.validGuessE, CryptoGames.SM.optNatEqE, CryptoGames.SM.healedByE,
      CryptoGames.SM.ltOptE, CryptoGames.SM.receiverOfE, CryptoGames.SM.boolEq,
      CryptoGames.SM.leN, CryptoGames.SM.maxN, isNoOpE] <;>
      repeat' (first | exact trivial | exact hnoT | exact hnoS | refine ⟨?_, ?_⟩)
  exact (liftReE_compilePureAuxExpr_noOp M _ hno fun ρ hp hρ =>
    exprFitsW_cAuthOKE_gen M hw64 L Δ hL hΔ tL htL tE sE ρ (htF ρ hp hρ) (hsF ρ hp hρ)) <~T le_rfl

/-- **CLOSED zero-work `SessOK` for `(redCKAAuthDFPaperBucketProgGen …).finish` (`0 ≤ outerDFXF`!)**
Zero `ckaOpMacro` calls, zero `query`/`sample` calls, arbitrary `A` and `Wd`! -/
theorem redCKAAuthDFPaperBucketProgGen_finish_sessOK {B0 L B Δcka Δbucket qep maxSkip : ℕ}
    (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
    (hw64 : 64 ≤ w) (hL : Fits w L) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + Δcka)))
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [ckaBucketEsTy, .bool]) → Prop) :
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (sEnc) A Wd P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.finish))
      (fun _ _ => True) 0 := by
  intro R M
  dsimp only [R, redCKAAuthDFPaperBucketProgGen, compilePureAuxComp]
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 0) (Bk := 0) ?_ ?_
  · rw [liftReC_ret_eq]
    exact (liftReE_pair (liftReE_fst (liftReE_var P _)) (liftReE_snd (liftReE_var P _))) <~T le_rfl
  · refine liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
      (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True)
      (Be := 0) (Bbody := 0)
      ((liftReE_snd (liftReE_var _ _)) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_bool _ false) <~T le_rfl)
      ?_
    rw [liftReC_ret_eq]
    have hAuth := cAuthOKE_sessOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
      (Γ := [.nat, ckaBucketEsTy, ckaBucketEsTy, .bool])
      M hw64 L (2 + Δcka) hL hΔ tL htL
      (.var .zero) (esG (.fst (.var (.succ .zero)))) (by trivial) (by trivial)
      (fun ρ => (P (envTl (envTl ρ)) ∧ True) ∧ True)
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
      (fun _ _ _ => by simp only [esG, compilePureAuxExpr, exprFitsW])
    refine SessOK.conseq (liftReE_and (liftReE_and (liftReE_not (liftReE_snd (liftReE_snd (liftReE_fst
          (liftReE_var _ (Computational.Proofs.ReductionDsl.MacroLift.mapVarAux M.fSort (.prod IdKey IdKey) (.succ .zero)))))))
        (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_fst
          (liftReE_var _ (Computational.Proofs.ReductionDsl.MacroLift.mapVarAux M.fSort (.prod IdKey IdKey) (.succ .zero)))))))))
      hAuth) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

/-- **Ready-to-plug `finish` field for `KitSessTriple`** on compiled `redCKAAuthDFPaperBucketProgGen`
(**exact bound `0 ≤ outerDFXF = 2 ^ 25`!**). -/
theorem compileCkaDF_bucket_finish_sessOK {B0 L B Δcka Δbucket qep maxSkip : ℕ}
    (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
    (hw64 : 64 ≤ w) (hL : Fits w L) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + Δcka)))
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (Pst : (mapTy (fSortCKA ℓ Pt) ckaBucketEsTy).denote → Prop) :
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK w (sEnc) A Wd
      (fun ρ : Env [R'.σ, .bool] =>
        Pst (envHd ρ).1 ∧ (envHd ρ).2 = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.finish)
      (fun _ _ => True) 0 := by
  intro R M R'
  exact ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    idOf M.opMacro M.sampMacro M.queryMacro R
    (Pst := Pst) (Qout := fun _ => True) (Bc := 0)
    (redCKAAuthDFPaperBucketProgGen_finish_sessOK idOf tL par hw64 hL hΔ htL _)

end Finish

/-! ## §3. `ckaStartRecvBucketParPaperAnsE` & `hooksCKABucketParPaperC.startRecv` -/

section StartRecvHook

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}

local notation "lRE" => liftReE C K Dh encPt encT decT lam

/-- Compact 4-op certificate bundle required by `ckaStartRecvBucketParPaperAnsE`:
`eqT`, `ckaReceive`, `prngUp`, and `fsInitReceiver`. Zero duplication with `OuterDFPrngOps`! -/
structure StartRecvOpCerts (idOf : Party → IdentityKey) (B0 : ℕ)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (BeqT BckaRecv BprngUp BfsInitR : ℕ) : Prop where
  eqT : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE I hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqT))
    (fun _ _ => True) BeqT
  ckaReceive : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaReceive))
    (fun _ _ => True) BckaRecv
  prngUp : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngUp))
    (fun _ _ => True) BprngUp
  fsInitReceiver : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitReceiver))
    (fun _ rs => RsInitPost rs) BfsInitR

/-- Postcondition for `ckaStartRecvBucketParPaperAnsE`: every newly initialized receiver epoch
state `some (some (_, (_, rs)))` satisfies `RsInitPost rs`. -/
@[expose] def startRecvAnsPost (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop) :
    Option (Option (Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote))) → Prop
  | some (some (_, (_, rs))) => RsInitPost rs
  | _ => True

private theorem liftReE_ckaOp_call {B0 : ℕ} {idOf : Party → IdentityKey}
    {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)} (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey))
    (hf : M.fSort = fSortCKA ℓ Pt) (o : CKAOp)
    {Q : (mapTy M.fSort ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)).denote → Prop} {Bop : ℕ}
    (hop : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE I hw0 (M.opMacro o))
      (fun _ y => Q y) Bop)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ) → Prop}
    {a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)}
    {Ba : ℕ} (ha : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr M a)) (fun _ _ => True) Ba)
    (haux : ∀ ρ, P ρ → ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr M (.op o a)))
      (fun _ y => Q y) (Ba + Bop) := by
  have _ := hf
  refine liftReE_letE ha ?_
  exact (liftReE_callPureMacroAux M.fSort (.prod IdKey IdKey) Γ hop).conseq (fun ρ h => haux (envTl ρ) h.1)
    (fun _ _ _ hy => hy) le_rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem startRecvAnsPost_mk {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {γv : Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {σ : BitVec 256}
    {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (h : RsInitPost rs) :
    startRecvAnsPost RsInitPost (some (some (γv, (σ, rs)))) := h

/-- **`SessOK` for `ckaStartRecvBucketParPaperAnsE` (`#57`-unique hook body):**
exact bound **`B_in + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))`** (reflecting
`rdslExpr` meta-level `let`-inlining of `kOut` 3× and `pOut` 2×), tracking `RsInitPost` on every
initialized receiver state! -/
theorem ckaStartRecvBucketParPaperAnsE_sessOK (idOf : Party → IdentityKey) (B0 Δbucket : ℕ) (hw64 : 64 ≤ w)
    (hΔ : Fits w Δbucket) (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δbucket)) (par : Bool)
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .γ)))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bt Bγ Bσ Btn : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr
          (⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩ :
            PureAuxBundle _ _ _ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) hE))
      (fun _ _ => True) Bh)
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr
          (⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩ :
            PureAuxBundle _ _ _ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) tE))
      (fun _ _ => True) Bt)
    (hγ : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr
          (⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩ :
            PureAuxBundle _ _ _ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) γvE))
      (fun _ _ => True) Bγ)
    (hσ : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr
          (⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩ :
            PureAuxBundle _ _ _ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) σE))
      (fun _ _ => True) Bσ)
    (htn : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr
          (⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩ :
            PureAuxBundle _ _ _ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) tnE))
      (fun _ _ => True) Btn) :
    let M : PureAuxBundle _ _ _ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
      ⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩
    SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (compilePureAuxExpr M (ckaStartRecvBucketParPaperAnsE Δbucket tL par hE tE γvE σE tnE)))
      (fun _ y => startRecvAnsPost RsInitPost y)
      ((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) := by
  intro M
  have hArgs := (liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ htn)))) <~T le_rfl
  dsimp only [ckaStartRecvBucketParPaperAnsE, compilePureAuxExpr]
  refine liftReE_letE hArgs ?_
  refine liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    (Be := BeqT) (Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR)
    ?_ (fun _ _ _ _ => trivial) ?_ ?_
  · -- `honest` lookup + `eqT` check (`BeqT` work)
    refine (liftReE_caseOpt (I := I) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      (Q := fun _ _ => True) (Be := 0) (Bbody := BeqT)
      ((liftReE_tget (liftReE_fst (liftReE_var _ _)) (liftReE_fst (liftReE_snd (liftReE_var _ _)))) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      ((liftReE_none _) <~T (Nat.zero_le _))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add BeqT).le
    refine (liftReE_ite (I := I) (Qc := fun _ _ => True) (Q := fun _ _ => True) (Bc := BeqT) (Bbody := 0) ?_
      ((liftReE_some (liftReE_snd (liftReE_var _ _))) <~T le_rfl)
      ((liftReE_none _) <~T le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.add_zero BeqT).le
    exact (liftReE_ckaOp_call M rfl .eqT hOps.eqT
      (a := .pair (.fst .v0) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
      ((liftReE_pair (liftReE_fst (liftReE_var _ _))
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))) <~T le_rfl)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1.1)) <~T (Nat.zero_add BeqT).le
  · -- `honest = none`
    have ht0 : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => (P (envTl ρ) ∧ True) ∧ True) (lRE I hw0
          (compilePureAuxExpr M (.fst (.snd (.var .zero)) :
            Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              ((.prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))) :: Γ)
              .nat)))
        (fun _ _ => True) 0 :=
      (liftReE_fst (I := I) (liftReE_snd (I := I) (liftReE_var (I := I) _ _))) <~T le_rfl
    have hvg := validGuessBucketParPaperE_sessOK (I := I) (A := A) (Wd := Wd) M hw64 Δbucket hΔ tL htL par
      (Γ := (.prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))) :: Γ)
      (tE := .fst (.snd (.var .zero)))
      (P := fun ρ => (P (envTl ρ) ∧ True) ∧ True)
      (Qt := fun _ _ => True) (Bt := 0) ht0
    refine (liftReE_ite (Q := fun _ y => startRecvAnsPost RsInitPost y)
      (Bc := 0) (Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR)
      (hvg <~T (Nat.add_zero 0).le)
      ?_
      ((liftReE_some (liftReE_none _)).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]; trivial)
        (Nat.zero_le _))).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    refine (liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      (Q := fun _ y => startRecvAnsPost RsInitPost y)
      (Be := 0) (Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR)
      ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _)))) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]; trivial) (Nat.zero_le _))
      ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    let ΓK : List (Ty (ckaSrcSig ℓ Pt)) :=
      (.base .γ) :: (.prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))) :: Γ
    have hAuxK : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) M.fSort (.prod IdKey IdKey) ΓK),
        ((P (envTl (envTl ρ)) ∧ True) ∧ True) ∧ True →
        ρ.get (auxVar M.fSort (.prod IdKey IdKey) ΓK) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1.1.1
    let eKOut :=
      Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := ΓK) CKAOp.ckaReceive
        (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
    have hKOut := (liftReE_ckaOp_call M rfl .ckaReceive hOps.ckaReceive
      (Γ := ΓK) (a := .pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
      (by
        refine SessOK.conseq (liftReE_pair (I := I) (liftReE_var (I := I) _ _)
          (liftReE_snd (I := I) (liftReE_snd (I := I) (liftReE_snd (I := I)
            (liftReE_snd (I := I) (liftReE_var (I := I) _ _))))))
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hAuxK) <~T (Nat.zero_add BckaRecv).le
    let ePOut :=
      Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := ΓK) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd eKOut))
    have hPOut := (liftReE_ckaOp_call M rfl .prngUp hOps.prngUp
      (Γ := ΓK) (a := .pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd eKOut))
      (by
        refine SessOK.conseq (liftReE_pair (I := I)
          (liftReE_fst (I := I) (liftReE_snd (I := I) (liftReE_snd (I := I)
            (liftReE_snd (I := I) (liftReE_var (I := I) _ _)))))
          (liftReE_snd (I := I) hKOut))
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BckaRecv).le)
      hAuxK) <~T le_rfl
    have hRs := liftReE_ckaOp_call M rfl .fsInitReceiver hOps.fsInitReceiver (Γ := ΓK) (a := .snd ePOut)
      (by
        refine SessOK.conseq (liftReE_snd (I := I) hPOut)
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hAuxK
    exact (liftReE_some (liftReE_some (liftReE_pair (liftReE_some (liftReE_fst hKOut))
      (liftReE_pair (liftReE_fst hPOut) hRs)))).conseq
      (fun _ h => h)
      (fun _ y _ hy => by
        rcases hy with ⟨_, ⟨⟨γv, σ, rs⟩, h1, rfl⟩, rfl⟩
        exact startRecvAnsPost_mk h1.2.2) (by omega)
  · -- `honest = some ik`
    let ΓI : List (Ty (ckaSrcSig ℓ Pt)) :=
      (.base .i) :: (.prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))) :: Γ
    have hAuxI : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) M.fSort (.prod IdKey IdKey) ΓI),
        (P (envTl (envTl ρ)) ∧ True) ∧ True →
        ρ.get (auxVar M.fSort (.prod IdKey IdKey) ΓI) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1.1
    let ePOut :=
      Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := ΓI) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.var .zero))
    have hPOut := (liftReE_ckaOp_call M rfl .prngUp hOps.prngUp
      (Γ := ΓI) (a := .pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.var .zero))
      (by
        refine SessOK.conseq (liftReE_pair (I := I)
          (liftReE_fst (I := I) (liftReE_snd (I := I) (liftReE_snd (I := I)
            (liftReE_snd (I := I) (liftReE_var (I := I) _ _)))))
          (liftReE_var (I := I) _ _)) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hAuxI) <~T (Nat.zero_add BprngUp).le
    have hRs := liftReE_ckaOp_call M rfl .fsInitReceiver hOps.fsInitReceiver (Γ := ΓI) (a := .snd ePOut)
      (by
        refine SessOK.conseq (liftReE_snd (I := I) hPOut)
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hAuxI
    have hγ' : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => (P (envTl (envTl ρ)) ∧ True) ∧ True)
        (lRE I hw0 (compilePureAuxExpr M
            (Expr.caseOpt (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := ΓI)
              (.fst (.snd (.snd (.var (.succ .zero)))))
              .none
              (.some (.fst (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaReceive
                (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))))))))
        (fun _ _ => True) BckaRecv := by
      refine (liftReE_caseOpt (I := I) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
        (Q := fun _ _ => True) (Be := 0) (Bbody := BckaRecv)
        ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _)))) <~T le_rfl)
        (fun _ _ _ _ => trivial)
        ((liftReE_none _) <~T (Nat.zero_le _))
        ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add BckaRecv).le
      exact (liftReE_some (liftReE_fst (liftReE_ckaOp_call M rfl .ckaReceive hOps.ckaReceive
        (Γ := (.base .γ) :: ΓI)
        (a := .pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))
        (by
          refine SessOK.conseq (liftReE_pair (I := I) (liftReE_var (I := I) _ _)
            (liftReE_snd (I := I) (liftReE_snd (I := I) (liftReE_snd (I := I)
              (liftReE_snd (I := I) (liftReE_var (I := I) _ _))))))
            (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1)))) <~T (Nat.zero_add BckaRecv).le
    exact (liftReE_some (liftReE_some (liftReE_pair hγ' (liftReE_pair (liftReE_fst hPOut) hRs)))).conseq
      (fun _ h => h)
      (fun _ y _ hy => by
        rcases hy with ⟨_, ⟨⟨γv, σ, rs⟩, h1, rfl⟩, rfl⟩
        exact startRecvAnsPost_mk h1.2.2) (by omega)

/-- **`SessOK` for `(hooksCKABucketParPaperC B Δcka Δbucket tL par).startRecv` (`#57` hook)**.
Preserves `startRecvAnsPost RsInitPost` on the first component and passes `hE` unchanged on the
second (with an optional pure postcondition `Qh` when `hh` yields `Qh`). -/
theorem hooksCKABucketParPaperC_startRecv_sessOK
    (idOf : Party → IdentityKey) (B0 B Δcka Δbucket : ℕ) (hw64 : 64 ≤ w) (hΔ : Fits w Δbucket) (tL : Option ℕ)
    (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δbucket)) (par : Bool)
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    {Ac : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wdc : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := Ac) (Wd := Wdc) (hw0 := hw0)
      idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .γ)))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bt Bγ Bσ Btn : ℕ} {Qh : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaHsTy).denote → Prop}
    (hh : SessOK w (aEnc ℓ Pt) Ac Wdc P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE))
      Qh Bh)
    (ht : SessOK w (aEnc ℓ Pt) Ac Wdc P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE))
      (fun _ _ => True) Bt)
    (hγ : SessOK w (aEnc ℓ Pt) Ac Wdc P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) γvE))
      (fun _ _ => True) Bγ)
    (hσ : SessOK w (aEnc ℓ Pt) Ac Wdc P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) σE))
      (fun _ _ => True) Bσ)
    (htn : SessOK w (aEnc ℓ Pt) Ac Wdc P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tnE))
      (fun _ _ => True) Btn) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let hk : CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy :=
      hooksCKABucketParPaperC B Δcka Δbucket tL par
    SessOK w (aEnc ℓ Pt) Ac Wdc P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp M (hk.startRecv hE ctxE pE tE γvE σE tnE)))
      (fun ρ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
          (.prod (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs)))))
            ckaHsTy)).denote) =>
        startRecvAnsPost RsInitPost y.1 ∧ Qh ρ y.2)
      (((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) + Bh) := by
  intro M hk
  dsimp only [hk, hooksCKABucketParPaperC, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hAns := ckaStartRecvBucketParPaperAnsE_sessOK (I := ckaTargetIface ℓ Pt) (A := Ac) (Wd := Wdc)
    idOf B0 Δbucket hw64 hΔ tL htL par hOps
    M.sampMacro M.queryMacro hE tE γvE σE tnE haux
    (hh <~T le_rfl) ht hγ hσ htn
  exact (liftReE_pair hAns hh) <~ le_rfl

/-- `bucketParPaperAuthCfgEC.injectFullE` (`0` extra work over `tE`). -/
theorem bucketParPaperAuthCfgEC_injectFullE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (hw64 : 64 ≤ w) (Δbucket : ℕ) (hΔ : Fits w Δbucket)
    (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + Δbucket))
    (par : Bool) {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat} {Bt : ℕ}
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr M tE)) (fun _ _ => True) Bt) :
    let cfg : CryptoGames.SM.Engine.ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) :=
      bucketParPaperAuthCfgEC Δbucket tL par
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
      (fun _ _ => True) (Bt + Bt) := by
  exact validGuessBucketParPaperE_sessOK M hw64 Δbucket hΔ tL htL par ht

end StartRecvHook

/-! ## §4. `init` wrapper (`(es, none)`) -/

section InitWrap

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}

/-- Zero-overhead wrapper turning a `SessOK` certificate on `initCKAEStateC ⟨true, tL, 0⟩ false`
into `SessOK` for `(redCKAAuthDFPaperBucketProgGen …).init` (paired with `winEp = none`). -/
theorem redCKAAuthDFPaperBucketProgGen_init_sessOK {B0 L B Δcka Δbucket qep maxSkip Binit : ℕ}
    (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop}
    {Qes : (mapTy (fSortCKA ℓ Pt) ckaEsTy).denote → Prop} (hinit :
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let initC : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) [.unit] ckaEsTy :=
        initCKAEStateC ⟨true, tL, 0⟩ (.bool false)
      SessOK w (aEnc ℓ Pt) A Wd P
        (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M initC))
        (fun _ es => Qes es) Binit) :
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.init))
      (fun _ y => Qes y.2.1 ∧ y.2.2 = none) Binit := by
  intro R M
  dsimp only [R, redCKAAuthDFPaperBucketProgGen, compilePureAuxComp]
  refine (liftReC_bind_ok hinit ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero Binit).le
  rw [liftReC_ret_eq]
  exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq (fun _ h => h)
    (fun ρ y hp hy => by
      rcases ρ with ⟨es, r⟩
      exact ⟨by simpa [envHd] using (hy.2.1 ▸ hp.2), hy.2.2⟩) le_rfl

end InitWrap

end Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket
