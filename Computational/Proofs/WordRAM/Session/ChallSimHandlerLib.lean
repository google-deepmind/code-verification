/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimLeafKit  -- proof-setup: allow-public-import LeafKit, opsAll, smLeafKit, and liftQFree_sm appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFExprFits  -- proof-setup: allow-public-import MirrorReach, MirrorFits, and mirror expression fits appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported theorems
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts

/-!
# Shared handler combinators & regime for non-DF `challSim` / `privRedB` (`ChallSimHandlerLib`, C7B)

**Not trusted.** Provides the lightweight infrastructure consumed by `ChallSimHandlers`:

* **`SmMirrorRegime w q qep B₀`**: mirror word-size headroom at the concrete `fig8RedsInst`
  parameters **`K = qFuel = q`, `Δ = 3`**, with `qep ≤ q + 5` (accounting for `fig8RedsInst`'s
  `qep' = qepClamp + 1 ≤ q + 5`) and `B₀ ≤ 2 ^ 60` (covering `fig8CapNat = 2 ^ 60 - 1`).
  Includes regime A (`w = 64, n = 2 ^ 20`) and regime B (`w = 192, n = 2 ^ 130`) satisfiability
  witnesses through both `of_bounds` and `of_hW`.
* **`srcLeaf_opFree` / `exprWork_eq_zero_of_opFree`**: zero dynamic work on op-free source `Expr`s.
* **`SrcOK.caseSum_src` / `SrcOK.sample_bool_src`**: source-invariant combinators supplementing
  `ChallSimDFHandlerSrcOK`.
* **`smBlankExpr_fits` / `smBlankExpr_work`**: direct word-fit and dynamic-work lemma for
  `smOpMacro .blank` (`privRedB` blanking map).
* **`mirrorValFitsW_of_reach`**: `ValFitsW w (aEnc ℓ Pt)` of `toVal (mirrorEnc st)` from
  `MirrorReach` (giving `reachVal` of `Fig8SimPkg.of_sessOK`).
* **`toVal_surj_sm`**: surjectivity of `toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt)` at any type.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMOp SMSamp mirrorEnc mirrorTy posTy recTy mSafeChE mLeakE mEpMgmtE mRecordE
  mDeleteE mAcceptE mChallContainsE mAfterCorrE smIface smSig)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty UniformSamplerTag atomicFig8Ops
  atomicSessionOps atomicSig fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimHandlerLib

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (opPure smBlankExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8MsgT toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smOpMacro
  smPureAuxBundle)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits MirrorFits.of_reach
 fits_mono' srcFitsW_mAcceptE srcFitsW_mAfterCorrE srcFitsW_mChallContainsE srcFitsW_mDeleteE
 srcFitsW_mEpMgmtE srcFitsW_mRecordE srcFitsW_mSafeChE)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (LeafKit SrcInv SrcLeaf SrcPost
  lExprOK_srcLeaf srcInv_cons srcPost_tl)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (opsAll)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (toDenSM_surjective
  toVal_surjective)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)

/-! ## 1. `SmMirrorRegime` at `K = qFuel = q`, `Δ = 3`, `qep ≤ q + 5`, `B₀ ≤ 2 ^ 60` -/

/-- Word-size constants for the non-DF Theorem 1 mirror (`challSimProg q 3 qep` /
`privRedBProg q 3 qep i`, `qFuel = K = q`, `Δ = 3`). `qep` corresponds to `qepClamp + 1 ≤ q + 5`
and `B₀` covers `fig8CapNat = 2 ^ 60 - 1`. -/
structure SmMirrorRegime (w q qep B₀ : ℕ) : Prop where
  hK : Fits w q
  h2 : Fits w 2
  hΔ : Fits w 3
  hqep : Fits w qep
  hD : Fits w (q * q + q + max qep B₀ + 3 + 1)

/-- Construct `SmMirrorRegime` from one explicit word bound (`2 * (q + 2) ^ 2 + 2 ^ 61 < 2 ^ w`)
and the frozen clamps (`qep ≤ q + 5` covers `qepClamp + 1`, `B₀ ≤ 2 ^ 60` covers `fig8CapNat`). -/
theorem SmMirrorRegime.of_bounds {w q qep B₀ : ℕ} (hqep : qep ≤ q + 5) (hB₀ : B₀ ≤ 2 ^ 60)
    (hq : Fits w (2 * (q + 2) ^ 2 + 2 ^ 61)) : SmMirrorRegime w q qep B₀ := by
  have hsq : q * q + 2 * q ≤ 2 * (q + 2) ^ 2 := by nlinarith
  have hmax : max qep B₀ ≤ q + 5 + 2 ^ 60 := by omega
  refine ⟨fits_mono' ?_ hq, fits_mono' ?_ hq, fits_mono' ?_ hq, fits_mono' ?_ hq,
    fits_mono' ?_ hq⟩
  · have : q ≤ 2 * (q + 2) ^ 2 := by nlinarith
    omega
  · omega
  · omega
  · have : q ≤ 2 * (q + 2) ^ 2 := by nlinarith
    omega
  · omega

/-- Construct `SmMirrorRegime` from the session `RAMWidthOK` hypothesis (`64 ≤ w`). -/
theorem SmMirrorRegime.of_hW {ℓ w n qep' q qep B₀ : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep' q n) n)
    (hqep : qep ≤ q + 5) (hB₀ : B₀ ≤ 2 ^ 60) : SmMirrorRegime w q qep B₀ := by
  have hH := Computational.Proofs.WordRAM.Session.OuterDFSimHooks.sessionRAMTimeMax_fits_headroom64
    hw64 hW
  refine SmMirrorRegime.of_bounds hqep hB₀ ?_
  unfold Fits
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hY' : 2 ^ 48 * (q + 2) ^ 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hH
  clear hH
  generalize (q + 2) ^ 2 = Y at hY' ⊢
  generalize 2 ^ w = X at hY' h64 ⊢
  omega

/-- `MirrorFits w 3 st` for any reachable mirror state at fuel `qFuel = q`. -/
theorem SmMirrorRegime.fits {w q qep B₀ k : ℕ} {Msg C : Type} {MsgOK : Msg → Prop}
    {CtOK : C → Prop} {st : CryptoGames.SM.Thm1.Mirror Msg C} (hR : SmMirrorRegime w q qep B₀)
    (hs : MirrorReach MsgOK CtOK B₀ qep q k st) : MirrorFits w 3 st :=
  MirrorFits.of_reach hs hR.hD

section SpecialisedFits

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)} {w q qep B₀ k : ℕ}
  {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}
  {MsgOK : Msg → Prop} {CtOK : C → Prop}
  {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {ρ : Env Γ}
  {st : CryptoGames.SM.Thm1.Mirror Msg C} {s : Expr O' Γ mirrorTy}

theorem srcFitsW_mSafeChE_sm {p : Expr O' Γ .bool} (hR : SmMirrorRegime w q qep B₀)
    (hreach : MirrorReach MsgOK CtOK B₀ qep q k st) (hs : s.eval ρ = mirrorEnc st)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mSafeChE 3 s p) ρ :=
  srcFitsW_mSafeChE hs (hR.fits hreach) hR.hΔ hsF hpF

theorem srcFitsW_mEpMgmtE_sm {p bad : Expr O' Γ .bool} (hR : SmMirrorRegime w q qep B₀)
    (hreach : MirrorReach MsgOK CtOK B₀ qep q k st) (hs : s.eval ρ = mirrorEnc st)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hbF : srcFitsW w OpOK bad ρ) :
    srcFitsW w OpOK (mEpMgmtE 3 qep s p bad) ρ :=
  srcFitsW_mEpMgmtE hs (hR.fits hreach) hR.hΔ hR.h2 hR.hqep hsF hpF hbF

theorem srcFitsW_mRecordE_sm {p isChall : Expr O' Γ .bool} {r : Expr O' Γ recTy}
    (hR : SmMirrorRegime w q qep B₀)
    (hreach : MirrorReach MsgOK CtOK B₀ qep q k st) (hs : s.eval ρ = mirrorEnc st)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hrF : srcFitsW w OpOK r ρ)
    (hcF : srcFitsW w OpOK isChall ρ) :
    srcFitsW w OpOK (mRecordE 3 s p r isChall) ρ :=
  srcFitsW_mRecordE hs (hR.fits hreach) hR.hΔ hsF hpF hrF hcF

theorem srcFitsW_mAcceptE_sm {p : Expr O' Γ .bool} {pos : Expr O' Γ posTy}
    (hR : SmMirrorRegime w q qep B₀)
    (hreach : MirrorReach MsgOK CtOK B₀ qep q k st) (hs : s.eval ρ = mirrorEnc st)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mAcceptE q s p pos) ρ :=
  srcFitsW_mAcceptE hs (hR.fits hreach) hR.hK hsF hpF hposF

theorem srcFitsW_mChallContainsE_sm {pos : Expr O' Γ posTy} (hR : SmMirrorRegime w q qep B₀)
    (hsF : srcFitsW w OpOK s ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mChallContainsE q s pos) ρ :=
  srcFitsW_mChallContainsE hR.hK hsF hposF

theorem srcFitsW_mAfterCorrE_sm {p : Expr O' Γ .bool} (hR : SmMirrorRegime w q qep B₀)
    (hreach : MirrorReach MsgOK CtOK B₀ qep q k st) (hs : s.eval ρ = mirrorEnc st)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mAfterCorrE q s p) ρ :=
  srcFitsW_mAfterCorrE hs (hR.fits hreach) hR.hK hsF hpF

end SpecialisedFits

/-! ## 2. Op-free expressions cost zero dynamic work -/

section OpFree

variable {S : Sig} {O : Ops S}

private theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (hg : ∀ x b, g x b = 0) :
    ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by simp [foldrX, hg, foldrX_zero f g hg xs z]

theorem exprWork_eq_zero_of_opFree (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), opsAll (fun _ => false) e = true →
      ∀ ρ, exprWork opX e ρ = 0 := by
  intro Γ t e
  induction e with
  | op _ _ _ => intro h; simp [opsAll] at h
  | foldrB K l z f ihl ihz ihf =>
      intro h ρ
      simp only [opsAll, Bool.and_eq_true] at h
      simp only [exprWork, ihl h.1.1, ihz h.1.2, zero_add]
      exact foldrX_zero _ _ (fun x b => ihf h.2 _) _ _
  | caseOpt e n s ihe ihn ihs =>
      intro h ρ
      simp only [opsAll, Bool.and_eq_true] at h
      simp only [exprWork, ihe h.1.1, zero_add]
      cases e.eval ρ <;> simp [ihn h.1.2, ihs h.2]
  | caseSum e l r ihe ihl ihr =>
      intro h ρ
      simp only [opsAll, Bool.and_eq_true] at h
      simp only [exprWork, ihe h.1.1, zero_add]
      cases e.eval ρ <;> simp [ihl h.1.2, ihr h.2]
  | _ => intro h ρ; simp_all [opsAll, exprWork, loopX]

end OpFree

/-! ## 3. Source-level `SrcLeaf` and missing `SrcOK.*_src` combinators -/

section Comb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    I₁ (withAtomicSmp I) auxT}
  {toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote}

/-- An op-free, `LiftQFree` source expression is a `SrcLeaf` at bound `0`. -/
theorem srcLeaf_opFree (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {e : Expr O₁ Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e))
    (hfree : opsAll (fun _ => false) e = true)
    (hR : ∀ aux ρs, R aux ρs → L.AuxOK aux ∧ srcFitsW w (L.OpOK aux) e ρs) :
    SrcLeaf K decT hw0 Wd L R e 0 :=
  ⟨hq, fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2,
    (exprWork_eq_zero_of_opFree _ e hfree ρs).le⟩⟩

/-- `caseSum` in source-invariant `SrcInv`/`SrcPost` form. -/
theorem srcOK_caseSum_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hl : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inl (envHd ρs'))) l
      (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inl (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb)
    (hr : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inr (envHd ρs'))) r
      (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inr (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseSum e l r)
      (SrcPost M.fSort toDen R S) (Be + Bb) := by
  refine .caseSum (SrcPost M.fSort toDen R (fun aux ρs v => e.eval ρs = .inl v))
    (SrcPost M.fSort toDen R (fun aux ρs v => e.eval ρs = .inr v))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨fun x hx => ?_, fun y hy => ?_⟩)
    (hl.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)
    (hr.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)
  · cases he : e.eval ρs with
    | inl v =>
        simp only [toVal, he] at hx
        injection hx with hx'
        subst hx'
        exact ⟨aux, ρs, v, rfl, hR, rfl, he⟩
    | inr _ => simp [toVal, he] at hx
  · cases he : e.eval ρs with
    | inl _ => simp [toVal, he] at hy
    | inr v =>
        simp only [toVal, he] at hy
        injection hy with hy'
        subst hy'
        exact ⟨aux, ρs, v, rfl, hR, rfl, he⟩

/-- `sample` (`SMSamp.bit`) for `smPureAuxBundle` (`Comp.sample UniformSamplerTag.bool .unit`). -/
theorem srcOK_sample_smBit
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CryptoVerification.E2E.RAM.Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (CryptoVerification.E2E.RAM.Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt (CryptoVerification.E2E.RAM.Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (CryptoVerification.E2E.RAM.Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt) w hw0))}
    {Γ : List (Ty (smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) Unit (Fig8C Pt)))}
    {Renv : (Ty.prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey).denote →
      Env Γ → Prop}
    {Bs : ℕ}
    (hBs : Wd.s UniformSamplerTag.bool () ≤ Bs) :
    SrcOK K decT hw0 enc A Wd (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (auxT := .prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey)
        (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (.sample (I := smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)) SMSamp.bit .unit)
      (SrcPost (auxT := .prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey)
        (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (t := (smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).smp.sTy SMSamp.bit) Renv (fun _ _ _ => True)) Bs := by
  have hcall : SessOK w enc A Wd
      (fun _ : Env (.unit :: mapCtx (fSortSM ℓ Pt) (.prod ReductionDsl.IdKey ReductionDsl.IdKey) Γ) =>
        True)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (fSortSM ℓ Pt) (.prod ReductionDsl.IdKey ReductionDsl.IdKey) Γ
          (Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := withAtomicSmp (fig8SmIface ℓ Pt)) UniformSamplerTag.bool .unit)))
      (fun _ _ => True) Bs :=
    (Fig8LiftReSOK.SessOK.liftRe_sample_bool (A := A) (Wd := Wd) (enc := enc)
      (P := fun _ => True) (Q := fun _ _ => True)
      (Be := 0) (Bs := Bs) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], hBs⟩)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
  refine SrcOK.lifted ?_
  change SessOK w enc A Wd _
    (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
      (.bind (.ret (Expr.unit : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ .unit))
        (callMacroAux (fSortSM ℓ Pt) (.prod ReductionDsl.IdKey ReductionDsl.IdKey) Γ
          (Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := withAtomicSmp (fig8SmIface ℓ Pt)) UniformSamplerTag.bool .unit)))) _ Bs
  have hu : SessOK w enc A Wd
      (SrcInv (auxT := .prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey)
        (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.ret Expr.unit))
      (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc)
      (P := SrcInv (auxT := .prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey)
        (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (Q := fun _ _ => True) .unit rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  have hk : SessOK w enc A Wd
      (fun ρ : Env (.unit :: mapCtx (fSortSM ℓ Pt) (.prod ReductionDsl.IdKey ReductionDsl.IdKey) Γ) =>
        SrcInv (auxT := .prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey)
          (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv (envTl ρ) ∧ True)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (callMacroAux (fSortSM ℓ Pt) (.prod ReductionDsl.IdKey ReductionDsl.IdKey) Γ
          (Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := withAtomicSmp (fig8SmIface ℓ Pt)) UniformSamplerTag.bool .unit)))
      (fun ρ y => SrcPost (auxT := .prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey)
        (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (t := .bool) Renv (fun _ _ _ => True) (envTl ρ) y) Bs :=
    hcall.conseq (fun _ _ => trivial)
      (fun ρ y h _ => by
        obtain ⟨aux, ρs, h1, hR⟩ := h.1
        exact ⟨aux, ρs, y, h1, hR, rfl, trivial⟩) le_rfl
  exact (Fig8LiftReSOK.SessOK.liftRe_bind hu hk).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le

end Comb

/-! ## 4. Direct fit/work bounds for `smBlankExpr` (`smOpMacro .blank`) -/

section SmBlank

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

omit [SampleableType Pt] in
/-- `smBlankExpr` (`smOpMacro .blank`) fits word width `w` unconditionally whenever `64 ≤ w ≤ 192`
and `ℓ < 10 ^ 6`. -/
theorem smBlankExpr_fits (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (x : (fig8MsgT ℓ Pt).denote) (aux : IdentityKey × IdentityKey) :
    exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam .blank)
      (.cons x (.cons aux .nil)) := by
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨trivial, trivial, ?_, ?_⟩
  · show (BitCodec.encode (List.Vector.replicate ℓ (0 : BitVec 8))).length < 2 ^ w
    rw [encode_plain_len]
    omega
  · unfold Fits opFitsK
    have hio : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (.inl (.inl .plainDefault)) () ≤ ℓ / 32 + 4 := by
      change (ReductionDsl.Ty.io .unit () +
          ReductionDsl.Ty.io ReductionDsl.PlainT (List.Vector.replicate ℓ 0#8)) ≤ ℓ / 32 + 4
      dsimp only [ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
        ReductionDsl.AtomicSort.blocks]
      omega
    have hm : 16 * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (.inl (.inl .plainDefault)) () + 1) ≤ 16 * 192 * (10 ^ 6 / 32 + 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    exact lt_of_le_of_lt hm (lt_of_lt_of_le (by norm_num) h2w)

omit [BitCodec Pt] [SampleableType Pt] in
/-- Exact `exprWork` of `smOpMacro .blank` = the single `.plainDefault` op weight. -/
theorem smBlankExpr_work
    (wf : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ)
    (x : (fig8MsgT ℓ Pt).denote) (aux : IdentityKey × IdentityKey) :
    exprWork wf (smOpMacro ℓ Pt C Dh encPt encT lam .blank) (.cons x (.cons aux .nil)) =
      wf (.inl (.inl AtomicPureOp.plainDefault)) () := by
  simp [smOpMacro, smBlankExpr, opPure, exprWork, Expr.eval]

end SmBlank

/-! ## 5. `ValFitsW` of an encoded `Thm1.Mirror` from `MirrorReach` -/

theorem toVal_surj_sm {ℓ : ℕ} {Pt : Type}
    (t : Ty (smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) Unit (Fig8C Pt)))
    (y : (mapTy (fSortSM ℓ Pt) t).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) t v := by
  obtain ⟨v, hv⟩ := toVal_surjective (fSortSM ℓ Pt) (toDenSM ℓ Pt) toDenSM_surjective t y
  exact ⟨v, hv.symm⟩

/-- `ValFitsW` of the lifted mirror state `toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st)`
follows directly from `MirrorReach` when `MsgOK`/`CtOK` imply `ValFitsW` of the encoded message
and ciphertext. -/
theorem mirrorValFitsW_of_reach {ℓ w q qep B₀ k : ℕ} {Pt : Type} [BitCodec Pt]
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    (hMsg : ∀ m, MsgOK m → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCt : ∀ c, CtOK c → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    {st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hReg : SmMirrorRegime w q qep B₀)
    (hs : MirrorReach MsgOK CtOK B₀ qep q k st) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortSM ℓ Pt) mirrorTy)
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st)) := by
  have hD := hReg.hD
  have hmax : max qep B₀ < 2 ^ w := fits_mono' (by omega) hD
  have hqmax : max q B₀ < 2 ^ w := fits_mono' (by omega) hD
  have hcomp : st.comp.length ≤ q * q :=
    hs.comp_le.trans (Nat.mul_le_mul_right q (Nat.sub_le q k))
  dsimp only [mirrorEnc, CryptoGames.SM.gsEnc, toVal, ValFitsW]
  refine ⟨⟨trivial, trivial⟩, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fits_mono' (hs.epoch_le .A) hmax, fits_mono' (hs.epoch_le .B) hmax⟩
  · exact ⟨fits_mono' (by have := hs.idx_le .A; omega) hReg.hK,
      fits_mono' (by have := hs.idx_le .B; omega) hReg.hK⟩
  · cases ht : st.tL with
    | none => exact trivial
    | some l => exact fits_mono' (hs.tL_ok l ht) hmax
  · refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact fits_mono' (by have := hs.trans_le; omega) hReg.hK
    · intro r hr
      simp only [List.mem_map] at hr
      rcases hr with ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
      obtain ⟨hep, hidx, hm, hc⟩ := hs.trans_ok r₀ hr₀
      exact ⟨⟨trivial, fits_mono' hep hReg.hqep, fits_mono' hidx hReg.hK⟩,
        hMsg r₀.msg hm, hCt r₀.ct hc⟩
  · refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact fits_mono' (by have := hs.chall_le; omega) hReg.hK
    · intro p hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨_, ⟨p₀, hp₀, rfl⟩, rfl⟩
      obtain ⟨hep, hidx⟩ := hs.chall_pos p₀ hp₀
      exact ⟨trivial, fits_mono' hep hReg.hqep, fits_mono' hidx hReg.hK⟩
  · refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact fits_mono' (by omega) hD
    · intro p hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨_, ⟨p₀, hp₀, rfl⟩, rfl⟩
      obtain ⟨hep, hidx⟩ := hs.comp_pos p₀ hp₀
      exact ⟨trivial, fits_mono' hep hReg.hqep, fits_mono' hidx hReg.hK⟩
  · exact ⟨fun i _ => fits_mono' (hs.maxAcc_le .A i) hqmax,
      fun i _ => fits_mono' (hs.maxAcc_le .B i) hqmax⟩
  · refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact fits_mono' (by have := hs.leaks_le; omega) hReg.hK
    · intro l hl
      simp only [List.mem_map] at hl
      rcases hl with ⟨l₀, hl₀, rfl⟩
      exact fits_mono' (hs.leaks_ok l₀ hl₀) hmax
  · refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact fits_mono' (by have := hs.corrs_le; omega) hReg.hK
    · intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
      exact ⟨trivial, fits_mono' (hs.corrs_ok x₀ hx₀) hmax⟩

end Computational.Proofs.WordRAM.Session.ChallSimHandlerLib
