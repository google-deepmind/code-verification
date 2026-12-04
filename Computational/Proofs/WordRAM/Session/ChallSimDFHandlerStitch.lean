/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK  -- proof-setup: allow-public-import SrcOK, SrcInv and SrcPost appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import smDFSrcSig, smDFSrcIface, smDFAuxT, sessDynKit, dfSessQueryCode_tight, dfTightQPre and fig8DFChalAnsA appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach  -- proof-setup: allow-public-import MirrorReach appears in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime  -- proof-setup: allow-public-import MirrorRegime appears in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import simHandleC'DFPaper, challSimDF'PaperProg and simInitCDF appear in exported theorems
import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit

/-!
# Parametric `SrcOK` assembly for `challSimDF'PaperProg` (C4B, SESS-ODF-3 `#53`)

**Not trusted.** Stitches source-level `SrcOK` certificates (in `SrcInv`/`SrcPost` form,
`ChallSimDFHandlerSrcOK`) for all three phases of `challSimDF'PaperProg K Δ qep`
(`DeliverForgePaperSim.lean:437-468`):

* **`srcOK_simHandleC'DFPaper`**: parametric 6-arm dispatch stitch for `simHandleC'DFPaper K Δ qep`.
  Accepts one `SrcOK` hypothesis per handler (`tr`, `ch`, `dl`, `ij`, `cr`, `df`) in the exact
  unwrapped `caseSum` context (`handleCtx_*`), bound `Bᵢ ≤ B`, with clean single-equality arm
  preconditions `armPre_*` (tying `q` in `[mirrorTy, smDFQ ℓ Pt]` directly to the unwrapped tag
  `arg`) and tag-wrapped postconditions `armPost_*`. All 5 `caseSum` scrutinees and all 6
  tag-wrapping returns are operator-free (`0` work), so the total `SrcOK` bound is **exact** `B`.
* **`srcOK_finishC'DFPaper`**: `SrcOK` of `(challSimDF'PaperProg K Δ qep).finish` at bound `0`.
* **`srcOK_simInitCDF`**, **`srcOK_simInitCDF_reach`**, and **`srcOK_simInitCDF_sessDynKit`**:
  `SrcOK` of `simInitCDF` (`DeliverForge.lean:200`), sampling `b ← sample SMSamp.bit ()` and
  returning `((), mirrorEnc { st := fun _ => (), b := b })` (satisfying `MirrorReach.init b`).
  Parametric over any `Wd.s UniformSamplerTag.bool () ≤ Bs`; at `sessDynKit`, the exact weight
  is **`6`**.
* **`srcOK_simHandleC'DFPaper_partial`**: sanity corollary wiring the 4 already-landed handlers
  (`hCh` = `ChallSimDFHandlerChallenge.srcOK_simChallC'DFPaper`,
   `hIj` = `ChallSimDFHandlerInjectDF.srcOK_simInjectCDF`,
   `hCr` = `ChallSimDFHandlerCorrupt.srcOK_simCorrCDFPaper`,
   `hDf` = `ChallSimDFHandlerInjectDF.srcOK_simDeliverForgeCDF`)
  leaving only `hTr` (transmit) and `hDl` (deliver) as explicit obligations.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var SMTagDF UniformSamplerTag
  atomicFig8Ops atomicSessionOps atomicSig fig8SmIfaceDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerStitch

open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.SM (SMOp SMSamp mirrorTy mirrorEnc mMk smQ smQDF smRDF
  simHandleC'DFPaper challSimDF'PaperProg simInitCDF
  simTransmitC'DFPaper simChallC'DFPaper simDeliverCDF simInjectCDF simCorrCDFPaper
  simDeliverForgeCDF)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork ExprOps exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy toVal callMacroAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCode_tight
  dfTightChalWeight)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smDFPureAuxBundle smOpMacro
  fig8SmOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (LeafKit SrcInv SrcPost SrcLeaf
  lExprOK_srcLeaf srcInv_cons envTl_mapEnvAux SrcOK.ret_src SrcOK.bind_src)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (smDFLeafKit liftQFree_smDF opsAll
  srcLeaf_noOps)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig smDFSrcIface smDFAuxT
  dfTightQPre)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)

/-! ## 1. Dropping `caseSum` combinator -/

section DropCaseSum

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

/-- A `caseSum` rule that strengthens branch preconditions from `R` + the matched constructor into
arbitrary weaker predicates `Rl` / `Rr` while propagating a target-level postcondition `Q` straight
down `envTl`, avoiding stacked intermediate-slot equalities across nested `caseSum`s. -/
private theorem caseSum_src_drop (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop}
    {Rl : auxT.denote → Env (a :: Γ) → Prop}
    {Rr : auxT.denote → Env (b :: Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hRl : ∀ aux (ρ' : Env (a :: Γ)),
      R aux (envTl ρ') → e.eval (envTl ρ') = .inl (envHd ρ') → Rl aux ρ')
    (hRr : ∀ aux (ρ' : Env (b :: Γ)),
      R aux (envTl ρ') → e.eval (envTl ρ') = .inr (envHd ρ') → Rr aux ρ')
    (hl : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen Rl) l
      (fun ρ' z => Q (envTl ρ') z) Bb)
    (hr : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen Rr) r
      (fun ρ' z => Q (envTl ρ') z) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseSum e l r) Q (Be + Bb) := by
  refine .caseSum (SrcPost M.fSort toDen R (fun _ ρs v => e.eval ρs = .inl v))
    (SrcPost M.fSort toDen R (fun _ ρs v => e.eval ρs = .inr v))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨fun x hx => ?_, fun y hy => ?_⟩)
    (hl.conseq (fun ρ' h => by
      obtain ⟨aux, ρs', h1, h2, h3⟩ := srcInv_cons M.fSort toDen ρ' h.2
      exact ⟨aux, ρs', h1, hRl aux ρs' h2 h3⟩)
      (fun _ _ _ h => h) le_rfl)
    (hr.conseq (fun ρ' h => by
      obtain ⟨aux, ρs', h1, h2, h3⟩ := srcInv_cons M.fSort toDen ρ' h.2
      exact ⟨aux, ρs', h1, hRr aux ρs' h2 h3⟩)
      (fun _ _ _ h => h) le_rfl)
  · change Sum.map _ _ _ = _ at hx
    cases hv : e.eval ρs with
    | inl v => rw [hv] at hx; cases hx; exact ⟨aux, ρs, v, rfl, hR, rfl, hv⟩
    | inr v => rw [hv] at hx; cases hx
  · change Sum.map _ _ _ = _ at hy
    cases hv : e.eval ρs with
    | inl v => rw [hv] at hy; cases hy
    | inr v => rw [hv] at hy; cases hy; exact ⟨aux, ρs, v, rfl, hR, rfl, hv⟩

end DropCaseSum

/-! ## 2. Handler dispatch contexts, variables, and `armPre` / `armPost` predicates -/

section DispatchDefs

variable (ℓ : ℕ) (Pt : Type)

/-- Source query sum type `SQDF` for `smDFPureAuxBundle` (reducible alias). -/
@[expose, reducible] def smDFQ : Ty (smDFSrcSig ℓ Pt) :=
  smQDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source reply sum type `SRDF` for `smDFPureAuxBundle` (reducible alias). -/
@[expose, reducible] def smDFR : Ty (smDFSrcSig ℓ Pt) :=
  smRDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Outer `smQ` remainder type after splitting off `.deliverForge`. -/
@[expose, reducible] def smDFRem4 : Ty (smDFSrcSig ℓ Pt) :=
  smQ Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Remainder type after splitting off `.corrupt`. -/
@[expose, reducible] def smDFRem3 : Ty (smDFSrcSig ℓ Pt) :=
  .sum (.sum (.sum ((smDFSrcIface ℓ Pt).dom .tr) ((smDFSrcIface ℓ Pt).dom .ch))
    ((smDFSrcIface ℓ Pt).dom .dl)) ((smDFSrcIface ℓ Pt).dom .ij)

/-- Remainder type after splitting off `.inject`. -/
@[expose, reducible] def smDFRem2 : Ty (smDFSrcSig ℓ Pt) :=
  .sum (.sum ((smDFSrcIface ℓ Pt).dom .tr) ((smDFSrcIface ℓ Pt).dom .ch))
    ((smDFSrcIface ℓ Pt).dom .dl)

/-- Remainder type after splitting off `.deliver`. -/
@[expose, reducible] def smDFRem1 : Ty (smDFSrcSig ℓ Pt) :=
  .sum ((smDFSrcIface ℓ Pt).dom .tr) ((smDFSrcIface ℓ Pt).dom .ch)

/-- Inner `caseSum` context for the `.transmit` arm of `simHandleC'DFPaper`. -/
@[expose, reducible] def handleCtxTr : List (Ty (smDFSrcSig ℓ Pt)) :=
  [(smDFSrcIface ℓ Pt).dom .tr, smDFRem1 ℓ Pt, smDFRem2 ℓ Pt, smDFRem3 ℓ Pt, smDFRem4 ℓ Pt,
    mirrorTy, smDFQ ℓ Pt]

/-- Inner `caseSum` context for the `.challenge` arm of `simHandleC'DFPaper`. -/
@[expose, reducible] def handleCtxCh : List (Ty (smDFSrcSig ℓ Pt)) :=
  [(smDFSrcIface ℓ Pt).dom .ch, smDFRem1 ℓ Pt, smDFRem2 ℓ Pt, smDFRem3 ℓ Pt, smDFRem4 ℓ Pt,
    mirrorTy, smDFQ ℓ Pt]

/-- Inner `caseSum` context for the `.deliver` arm of `simHandleC'DFPaper`. -/
@[expose, reducible] def handleCtxDl : List (Ty (smDFSrcSig ℓ Pt)) :=
  [(smDFSrcIface ℓ Pt).dom .dl, smDFRem2 ℓ Pt, smDFRem3 ℓ Pt, smDFRem4 ℓ Pt,
    mirrorTy, smDFQ ℓ Pt]

/-- Inner `caseSum` context for the `.inject` arm of `simHandleC'DFPaper`. -/
@[expose, reducible] def handleCtxIj : List (Ty (smDFSrcSig ℓ Pt)) :=
  [(smDFSrcIface ℓ Pt).dom .ij, smDFRem3 ℓ Pt, smDFRem4 ℓ Pt, mirrorTy, smDFQ ℓ Pt]

/-- Inner `caseSum` context for the `.corrupt` arm of `simHandleC'DFPaper`. -/
@[expose, reducible] def handleCtxCr : List (Ty (smDFSrcSig ℓ Pt)) :=
  [(smDFSrcIface ℓ Pt).dom .cr, smDFRem4 ℓ Pt, mirrorTy, smDFQ ℓ Pt]

/-- Inner `caseSum` context for the `.deliverForge` arm of `simHandleC'DFPaper`. -/
@[expose, reducible] def handleCtxDf : List (Ty (smDFSrcSig ℓ Pt)) :=
  [(smDFSrcIface ℓ Pt).dom .df, mirrorTy, smDFQ ℓ Pt]

/-- Mirror-state de Bruijn variable in `handleCtxTr` (`v5`). -/
@[expose, reducible] def vsTr : Var (handleCtxTr ℓ Pt) mirrorTy :=
  .succ (.succ (.succ (.succ (.succ .zero))))

/-- Mirror-state de Bruijn variable in `handleCtxCh` (`v5`). -/
@[expose, reducible] def vsCh : Var (handleCtxCh ℓ Pt) mirrorTy :=
  .succ (.succ (.succ (.succ (.succ .zero))))

/-- Mirror-state de Bruijn variable in `handleCtxDl` (`v4`). -/
@[expose, reducible] def vsDl : Var (handleCtxDl ℓ Pt) mirrorTy :=
  .succ (.succ (.succ (.succ .zero)))

/-- Mirror-state de Bruijn variable in `handleCtxIj` (`v3`). -/
@[expose, reducible] def vsIj : Var (handleCtxIj ℓ Pt) mirrorTy :=
  .succ (.succ (.succ .zero))

/-- Mirror-state de Bruijn variable in `handleCtxCr` (`v2`). -/
@[expose, reducible] def vsCr : Var (handleCtxCr ℓ Pt) mirrorTy :=
  .succ (.succ .zero)

/-- Mirror-state de Bruijn variable in `handleCtxDf` (`v1`). -/
@[expose, reducible] def vsDf : Var (handleCtxDf ℓ Pt) mirrorTy :=
  .succ .zero

variable {ℓ Pt}

/-- Drops the 5 sum-split slots of `handleCtxTr` to recover the outer `[mirrorTy, smDFQ]` env. -/
@[expose, reducible] def handleBaseTr (ρ : Env (handleCtxTr ℓ Pt)) :
    Env [mirrorTy, smDFQ ℓ Pt] :=
  envTl (envTl (envTl (envTl (envTl ρ))))

/-- Drops the 5 sum-split slots of `handleCtxCh` to recover the outer `[mirrorTy, smDFQ]` env. -/
@[expose, reducible] def handleBaseCh (ρ : Env (handleCtxCh ℓ Pt)) :
    Env [mirrorTy, smDFQ ℓ Pt] :=
  envTl (envTl (envTl (envTl (envTl ρ))))

/-- Drops the 4 sum-split slots of `handleCtxDl` to recover the outer `[mirrorTy, smDFQ]` env. -/
@[expose, reducible] def handleBaseDl (ρ : Env (handleCtxDl ℓ Pt)) :
    Env [mirrorTy, smDFQ ℓ Pt] :=
  envTl (envTl (envTl (envTl ρ)))

/-- Drops the 3 sum-split slots of `handleCtxIj` to recover the outer `[mirrorTy, smDFQ]` env. -/
@[expose, reducible] def handleBaseIj (ρ : Env (handleCtxIj ℓ Pt)) :
    Env [mirrorTy, smDFQ ℓ Pt] :=
  envTl (envTl (envTl ρ))

/-- Drops the 2 sum-split slots of `handleCtxCr` to recover the outer `[mirrorTy, smDFQ]` env. -/
@[expose, reducible] def handleBaseCr (ρ : Env (handleCtxCr ℓ Pt)) :
    Env [mirrorTy, smDFQ ℓ Pt] :=
  envTl (envTl ρ)

/-- Drops the 1 sum-split slot of `handleCtxDf` to recover the outer `[mirrorTy, smDFQ]` env. -/
@[expose, reducible] def handleBaseDf (ρ : Env (handleCtxDf ℓ Pt)) :
    Env [mirrorTy, smDFQ ℓ Pt] :=
  envTl ρ

/-- Clean precondition for the `.transmit` arm: `R` on `[s, q]` plus `q = .transmit arg`. -/
@[expose, reducible] def armPreTr
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxTr ℓ Pt)) : Prop :=
  R aux (handleBaseTr ρ) ∧
    (handleBaseTr ρ).get (.succ .zero) = .inl (.inl (.inl (.inl (.inl (envHd ρ)))))

/-- Clean precondition for the `.challenge` arm: `R` on `[s, q]` plus `q = .challenge arg`. -/
@[expose, reducible] def armPreCh
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxCh ℓ Pt)) : Prop :=
  R aux (handleBaseCh ρ) ∧
    (handleBaseCh ρ).get (.succ .zero) = .inl (.inl (.inl (.inl (.inr (envHd ρ)))))

/-- Clean precondition for the `.deliver` arm: `R` on `[s, q]` plus `q = .deliver arg`. -/
@[expose, reducible] def armPreDl
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxDl ℓ Pt)) : Prop :=
  R aux (handleBaseDl ρ) ∧
    (handleBaseDl ρ).get (.succ .zero) = .inl (.inl (.inl (.inr (envHd ρ))))

/-- Clean precondition for the `.inject` arm: `R` on `[s, q]` plus `q = .inject arg`. -/
@[expose, reducible] def armPreIj
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxIj ℓ Pt)) : Prop :=
  R aux (handleBaseIj ρ) ∧
    (handleBaseIj ρ).get (.succ .zero) = .inl (.inl (.inr (envHd ρ)))

/-- Clean precondition for the `.corrupt` arm: `R` on `[s, q]` plus `q = .corrupt arg`. -/
@[expose, reducible] def armPreCr
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxCr ℓ Pt)) : Prop :=
  R aux (handleBaseCr ρ) ∧
    (handleBaseCr ρ).get (.succ .zero) = .inl (.inr (envHd ρ))

/-- Clean precondition for the `.deliverForge` arm: `R` on `[s, q]` plus `q = .deliverForge arg`. -/
@[expose, reducible] def armPreDf
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxDf ℓ Pt)) : Prop :=
  R aux (handleBaseDf ρ) ∧
    (handleBaseDf ρ).get (.succ .zero) = .inr (envHd ρ)

/-- Wrapped postcondition for the `.transmit` arm (`r ↦ .inl⁵ r`). -/
@[expose, reducible] def armPostTr
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxTr ℓ Pt))
    (v : (Ty.prod ((smDFSrcIface ℓ Pt).cod .tr) mirrorTy :
      Ty (smDFSrcSig ℓ Pt)).denote) : Prop :=
  S aux (handleBaseTr ρ) (.inl (.inl (.inl (.inl (.inl v.1)))), v.2)

/-- Wrapped postcondition for the `.challenge` arm (`r ↦ .inl⁴ (.inr r)`). -/
@[expose, reducible] def armPostCh
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxCh ℓ Pt))
    (v : (Ty.prod ((smDFSrcIface ℓ Pt).cod .ch) mirrorTy :
      Ty (smDFSrcSig ℓ Pt)).denote) : Prop :=
  S aux (handleBaseCh ρ) (.inl (.inl (.inl (.inl (.inr v.1)))), v.2)

/-- Wrapped postcondition for the `.deliver` arm (`r ↦ .inl³ (.inr r)`). -/
@[expose, reducible] def armPostDl
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxDl ℓ Pt))
    (v : (Ty.prod ((smDFSrcIface ℓ Pt).cod .dl) mirrorTy :
      Ty (smDFSrcSig ℓ Pt)).denote) : Prop :=
  S aux (handleBaseDl ρ) (.inl (.inl (.inl (.inr v.1))), v.2)

/-- Wrapped postcondition for the `.inject` arm (`r ↦ .inl² (.inr r)`). -/
@[expose, reducible] def armPostIj
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxIj ℓ Pt))
    (v : (Ty.prod ((smDFSrcIface ℓ Pt).cod .ij) mirrorTy :
      Ty (smDFSrcSig ℓ Pt)).denote) : Prop :=
  S aux (handleBaseIj ρ) (.inl (.inl (.inr v.1)), v.2)

/-- Wrapped postcondition for the `.corrupt` arm (`r ↦ .inl (.inr r)`). -/
@[expose, reducible] def armPostCr
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxCr ℓ Pt))
    (v : (Ty.prod ((smDFSrcIface ℓ Pt).cod .cr) mirrorTy :
      Ty (smDFSrcSig ℓ Pt)).denote) : Prop :=
  S aux (handleBaseCr ρ) (.inl (.inr v.1), v.2)

/-- Wrapped postcondition for the `.deliverForge` arm (`r ↦ .inr r`). -/
@[expose, reducible] def armPostDf
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (aux : (smDFAuxT ℓ Pt).denote) (ρ : Env (handleCtxDf ℓ Pt))
    (v : (Ty.prod ((smDFSrcIface ℓ Pt).cod .df) mirrorTy :
      Ty (smDFSrcSig ℓ Pt)).denote) : Prop :=
  S aux (handleBaseDf ρ) (.inr v.1, v.2)

end DispatchDefs

/-! ## 3. Core parametric `SrcOK` theorems (`handle`, `finish`, `init`) -/

private theorem srcFitsW_mMk_init
    {Key St St₂ Msg Coins RCoins C : Type}
    {O' : Ops (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C)}
    {w : ℕ} {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}
    (h0 : MainSecurity.Fits w 0) (ρ : Env [.bool, .unit]) :
    srcFitsW w OpOK
      (Expr.pair (Expr.unit (O := O'))
        (mMk (Expr.pair Expr.unit Expr.unit) Expr.v0 (.bool false)
          (Expr.pair (.nat 0) (.nat 0)) (Expr.pair (.nat 0) (.nat 0))
          .none .nil .nil .nil
          (Expr.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .nil .nil)) ρ :=
  ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, ⟨h0, h0⟩, ⟨h0, h0⟩,
    trivial, trivial, trivial, trivial, ⟨h0, h0⟩, trivial, trivial⟩

private theorem opsAll_mMk_init
    {Key St St₂ Msg Coins RCoins C : Type}
    {O' : Ops (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C)} :
    opsAll (fun _ => false)
      (Expr.pair (Expr.unit (O := O') (Γ := [.bool, .unit]))
        (mMk (Expr.pair Expr.unit Expr.unit) Expr.v0 (.bool false)
          (Expr.pair (.nat 0) (.nat 0)) (Expr.pair (.nat 0) (.nat 0))
          .none .nil .nil .nil
          (Expr.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .nil .nil)) = true :=
  rfl

private theorem eval_mMk_init
    {Key St St₂ Msg Coins RCoins C : Type}
    {O' : Ops (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C)} (b : Bool) :
    (Expr.pair (Expr.unit (O := O') (Γ := [.bool, .unit]))
      (mMk (Expr.pair Expr.unit Expr.unit) Expr.v0 (.bool false)
        (Expr.pair (.nat 0) (.nat 0)) (Expr.pair (.nat 0) (.nat 0))
        .none .nil .nil .nil
        (Expr.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .nil .nil)).eval
      (.cons b (.cons () .nil)) =
      ((), mirrorEnc (Key := Key) (St := St) (St₂ := St₂) (Msg := Msg) (Coins := Coins)
        (RCoins := RCoins) (C := C) ({ st := fun _ => (), b := b })) := by
  rfl

section Core

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Kml : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C Kml Dh encPt encT decT lam)
    (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}

/-- **Parametric `handle` stitch for `simHandleC'DFPaper K Δ qep`** (`DeliverForgePaperSim.lean:437`).
Takes arbitrary `Wd`, `A`, `K Δ qep : ℕ`, `B`, `B₁..B₆ ≤ B`, and the 6 arm `SrcOK` proofs in their
exact `caseSum` contexts (`armPre*` / `armPost*`). All 5 `caseSum` scrutinees and all 6 tag-wrapping
returns are operator-free (`0` work), so the total bound is **exact** `B`. -/
theorem srcOK_simHandleC'DFPaper
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    (K Δ qep B B₁ B₂ B₃ B₄ B₅ B₆ : ℕ)
    (hB₁ : B₁ ≤ B) (hB₂ : B₂ ≤ B) (hB₃ : B₃ ≤ B)
    (hB₄ : B₄ ≤ B) (hB₅ : B₅ ≤ B) (hB₆ : B₆ ≤ B)
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, smDFQ ℓ Pt] →
      (Ty.prod (smDFR ℓ Pt) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (hR_aux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B))
    (hTr : SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreTr R))
      (simTransmitC'DFPaper Δ qep (.var (vsTr ℓ Pt)) (.var .zero))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreTr R) (armPostTr S)) B₁)
    (hCh : SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreCh R))
      (simChallC'DFPaper Δ qep (.var (vsCh ℓ Pt)) (.var .zero))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreCh R) (armPostCh S)) B₂)
    (hDl : SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreDl R))
      (simDeliverCDF K (.var (vsDl ℓ Pt)) (.var .zero))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreDl R) (armPostDl S)) B₃)
    (hIj : SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreIj R))
      (simInjectCDF K (.var (vsIj ℓ Pt)) (.var .zero))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreIj R) (armPostIj S)) B₄)
    (hCr : SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreCr R))
      (simCorrCDFPaper K (.var (vsCr ℓ Pt)) (.var .zero))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreCr R) (armPostCr S)) B₅)
    (hDf : SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreDf R))
      (simDeliverForgeCDF K (.var (vsDf ℓ Pt)) (.var .zero))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreDf R) (armPostDf S)) B₆) :
    SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (simHandleC'DFPaper K Δ qep)
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) B := by
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp
  let Q0 := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S
  -- Depth-0 bound rewrite: `0 + (0 + (0 + (0 + (0 + B)))) = B`.
  unfold simHandleC'DFPaper
  -- Helper rewrites via outer `SrcOK.conseq` FIRST so Lean sees the exact `caseSum` AST immediately.
  -- Split 1 (`q` : `SQDF` into `smDFRem4` | `df`).
  refine SrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (show 0 + B ≤ B by omega)
  refine caseSum_src_drop L (Q := Q0) (Be := 0) (Bb := B)
    (Rl := fun aux (ρ₁ : Env [smDFRem4 ℓ Pt, mirrorTy, smDFQ ℓ Pt]) =>
      R aux (envTl ρ₁) ∧ (envTl ρ₁).get (.succ .zero) = .inl (envHd ρ₁))
    (Rr := armPreDf R)
    (srcLeaf_noOps idOf OpOK hOp _ rfl hR_aux (fun _ _ _ => trivial))
    (fun _ ρ₁ hR he => ⟨hR, by simpa [Expr.eval, Expr.v1] using he⟩)
    (fun _ ρ₁ hR he => ⟨hR, by simpa [Expr.eval, Expr.v1] using he⟩) ?_ ?_
  · -- Split 2 (`q₁` : `smDFRem4` into `smDFRem3` | `cr`).
    refine SrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (show 0 + B ≤ B by omega)
    refine caseSum_src_drop L (Q := fun ρ₁ z => Q0 (envTl ρ₁) z) (Be := 0) (Bb := B)
      (Rl := fun aux (ρ₂ : Env [smDFRem3 ℓ Pt, smDFRem4 ℓ Pt, mirrorTy, smDFQ ℓ Pt]) =>
        R aux (envTl (envTl ρ₂)) ∧
          (envTl (envTl ρ₂)).get (.succ .zero) = .inl (.inl (envHd ρ₂)))
      (Rr := armPreCr R)
      (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a _ h => hR_aux a _ h.1) (fun _ _ _ => trivial))
      (fun _ ρ₂ h hq => ⟨h.1, by
        have hq' : envHd (envTl ρ₂) = .inl (envHd ρ₂) := by
          cases ρ₂ with | cons _ ρ₁ => cases ρ₁; exact hq
        rw [h.2, hq']⟩)
      (fun _ ρ₂ h hq => ⟨h.1, by
        have hq' : envHd (envTl ρ₂) = .inr (envHd ρ₂) := by
          cases ρ₂ with | cons _ ρ₁ => cases ρ₁; exact hq
        rw [h.2, hq']⟩) ?_ ?_
    · -- Split 3 (`q₂` : `smDFRem3` into `smDFRem2` | `ij`).
      refine SrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (show 0 + B ≤ B by omega)
      refine caseSum_src_drop L
        (Q := fun ρ₂ z => Q0 (envTl (envTl ρ₂)) z) (Be := 0) (Bb := B)
        (Rl := fun aux (ρ₃ : Env [smDFRem2 ℓ Pt, smDFRem3 ℓ Pt, smDFRem4 ℓ Pt, mirrorTy,
          smDFQ ℓ Pt]) =>
          R aux (envTl (envTl (envTl ρ₃))) ∧
            (envTl (envTl (envTl ρ₃))).get (.succ .zero) = .inl (.inl (.inl (envHd ρ₃))))
        (Rr := armPreIj R)
        (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a _ h => hR_aux a _ h.1) (fun _ _ _ => trivial))
        (fun _ ρ₃ h hq => ⟨h.1, by
          have hq' : envHd (envTl ρ₃) = .inl (envHd ρ₃) := by
            cases ρ₃ with | cons _ ρ₂ => cases ρ₂; exact hq
          rw [h.2, hq']⟩)
        (fun _ ρ₃ h hq => ⟨h.1, by
          have hq' : envHd (envTl ρ₃) = .inr (envHd ρ₃) := by
            cases ρ₃ with | cons _ ρ₂ => cases ρ₂; exact hq
          rw [h.2, hq']⟩) ?_ ?_
      · -- Split 4 (`q₃` : `smDFRem2` into `smDFRem1` | `dl`).
        refine SrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (show 0 + B ≤ B by omega)
        refine caseSum_src_drop L
          (Q := fun ρ₃ z => Q0 (envTl (envTl (envTl ρ₃))) z) (Be := 0) (Bb := B)
          (Rl := fun aux (ρ₄ : Env [smDFRem1 ℓ Pt, smDFRem2 ℓ Pt, smDFRem3 ℓ Pt, smDFRem4 ℓ Pt,
            mirrorTy, smDFQ ℓ Pt]) =>
            R aux (envTl (envTl (envTl (envTl ρ₄)))) ∧
              (envTl (envTl (envTl (envTl ρ₄)))).get (.succ .zero) =
                .inl (.inl (.inl (.inl (envHd ρ₄)))))
          (Rr := armPreDl R)
          (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a _ h => hR_aux a _ h.1) (fun _ _ _ => trivial))
          (fun _ ρ₄ h hq => ⟨h.1, by
            have hq' : envHd (envTl ρ₄) = .inl (envHd ρ₄) := by
              cases ρ₄ with | cons _ ρ₃ => cases ρ₃; exact hq
            rw [h.2, hq']⟩)
          (fun _ ρ₄ h hq => ⟨h.1, by
            have hq' : envHd (envTl ρ₄) = .inr (envHd ρ₄) := by
              cases ρ₄ with | cons _ ρ₃ => cases ρ₃; exact hq
            rw [h.2, hq']⟩) ?_ ?_
        · -- Split 5 (`q₄` : `smDFRem1` into `tr` | `ch`).
          refine SrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (show 0 + B ≤ B by omega)
          refine caseSum_src_drop L
            (Q := fun ρ₄ z => Q0 (envTl (envTl (envTl (envTl ρ₄)))) z) (Be := 0) (Bb := B)
            (Rl := armPreTr R)
            (Rr := armPreCh R)
            (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a _ h => hR_aux a _ h.1)
              (fun _ _ _ => trivial))
            (fun _ ρ₅ h hq => ⟨h.1, by
              have hq' : envHd (envTl ρ₅) = .inl (envHd ρ₅) := by
                cases ρ₅ with | cons _ ρ₄ => cases ρ₄; exact hq
              rw [h.2, hq']⟩)
            (fun _ ρ₅ h hq => ⟨h.1, by
              have hq' : envHd (envTl ρ₅) = .inr (envHd ρ₅) := by
                cases ρ₅ with | cons _ ρ₄ => cases ρ₄; exact hq
              rw [h.2, hq']⟩) ?_ ?_
          · -- Arm 1: `.transmit`
            refine SrcOK.conseq
              (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreTr R)
                (fun aux ρs v => S aux (handleBaseTr ρs) v))
              ?_ (fun _ h => h)
              (fun _ _ _ h => by
                obtain ⟨aux, ρs, v, h1, hpre, h2, hS⟩ := h
                exact ⟨aux, handleBaseTr ρs, v, by rw [h1]; simp only [envTl_mapEnvAux],
                  hpre.1, h2, hS⟩)
              (show B₁ + 0 ≤ B by omega)
            refine SrcOK.bind_src hTr ?_
            refine SrcOK.ret_src L
              (srcLeaf_noOps idOf OpOK hOp _ rfl
                (fun a _ h => hR_aux a _ h.1.1)
                (fun _ _ _ => ⟨trivial, trivial⟩))
              (fun _ ρs h => by cases ρs; exact h.2)
          · -- Arm 2: `.challenge`
            refine SrcOK.conseq
              (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreCh R)
                (fun aux ρs v => S aux (handleBaseCh ρs) v))
              ?_ (fun _ h => h)
              (fun _ _ _ h => by
                obtain ⟨aux, ρs, v, h1, hpre, h2, hS⟩ := h
                exact ⟨aux, handleBaseCh ρs, v, by rw [h1]; simp only [envTl_mapEnvAux],
                  hpre.1, h2, hS⟩)
              (show B₂ + 0 ≤ B by omega)
            refine SrcOK.bind_src hCh ?_
            refine SrcOK.ret_src L
              (srcLeaf_noOps idOf OpOK hOp _ rfl
                (fun a _ h => hR_aux a _ h.1.1)
                (fun _ _ _ => ⟨trivial, trivial⟩))
              (fun _ ρs h => by cases ρs; exact h.2)
        · -- Arm 3: `.deliver`
          refine SrcOK.conseq
            (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreDl R)
              (fun aux ρs v => S aux (handleBaseDl ρs) v))
            ?_ (fun _ h => h)
            (fun _ _ _ h => by
              obtain ⟨aux, ρs, v, h1, hpre, h2, hS⟩ := h
              exact ⟨aux, handleBaseDl ρs, v, by rw [h1]; simp only [envTl_mapEnvAux],
                hpre.1, h2, hS⟩)
            (show B₃ + 0 ≤ B by omega)
          refine SrcOK.bind_src hDl ?_
          refine SrcOK.ret_src L
            (srcLeaf_noOps idOf OpOK hOp _ rfl
              (fun a _ h => hR_aux a _ h.1.1)
              (fun _ _ _ => ⟨trivial, trivial⟩))
            (fun _ ρs h => by cases ρs; exact h.2)
      · -- Arm 4: `.inject`
        refine SrcOK.conseq
          (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreIj R)
            (fun aux ρs v => S aux (handleBaseIj ρs) v))
          ?_ (fun _ h => h)
          (fun _ _ _ h => by
            obtain ⟨aux, ρs, v, h1, hpre, h2, hS⟩ := h
            exact ⟨aux, handleBaseIj ρs, v, by rw [h1]; simp only [envTl_mapEnvAux],
              hpre.1, h2, hS⟩)
          (show B₄ + 0 ≤ B by omega)
        refine SrcOK.bind_src hIj ?_
        refine SrcOK.ret_src L
          (srcLeaf_noOps idOf OpOK hOp _ rfl
            (fun a _ h => hR_aux a _ h.1.1)
            (fun _ _ _ => ⟨trivial, trivial⟩))
          (fun _ ρs h => by cases ρs; exact h.2)
    · -- Arm 5: `.corrupt`
      refine SrcOK.conseq
        (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreCr R)
          (fun aux ρs v => S aux (handleBaseCr ρs) v))
        ?_ (fun _ h => h)
        (fun _ _ _ h => by
          obtain ⟨aux, ρs, v, h1, hpre, h2, hS⟩ := h
          exact ⟨aux, handleBaseCr ρs, v, by rw [h1]; simp only [envTl_mapEnvAux],
            hpre.1, h2, hS⟩)
        (show B₅ + 0 ≤ B by omega)
      refine SrcOK.bind_src hCr ?_
      refine SrcOK.ret_src L
        (srcLeaf_noOps idOf OpOK hOp _ rfl
          (fun a _ h => hR_aux a _ h.1.1)
          (fun _ _ _ => ⟨trivial, trivial⟩))
        (fun _ ρs h => by cases ρs; exact h.2)
  · -- Arm 6: `.deliverForge`
    refine SrcOK.conseq
      (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (armPreDf R)
        (fun aux ρs v => S aux (handleBaseDf ρs) v))
      ?_ (fun _ h => h)
      (fun _ _ _ h => by
        obtain ⟨aux, ρs, v, h1, hpre, h2, hS⟩ := h
        exact ⟨aux, handleBaseDf ρs, v, by rw [h1]; simp only [envTl_mapEnvAux],
          hpre.1, h2, hS⟩)
      (show B₆ + 0 ≤ B by omega)
    refine SrcOK.bind_src hDf ?_
    refine SrcOK.ret_src L
      (srcLeaf_noOps idOf OpOK hOp _ rfl
        (fun a _ h => hR_aux a _ h.1.1)
        (fun _ _ _ => ⟨trivial, trivial⟩))
      (fun _ ρs h => by cases ρs; exact h.2)

/-- **Finish phase `SrcOK` for `challSimDF'PaperProg K Δ qep`** (`DeliverForgePaperSim.lean:468`,
`rdsl [_, guess] do return guess`). Bound is **`0`**. -/
theorem srcOK_finishC'DFPaper
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    (K Δ qep : ℕ)
    (R : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, .bool] → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env [mirrorTy, .bool] → Bool → Prop)
    (hR_aux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B))
    (hS : ∀ aux ρs, R aux ρs → S aux ρs (ρs.get (.succ .zero))) :
    SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (challSimDF'PaperProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt)
        (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
        (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
        (blank := CryptoGames.LibsignalSM.lBlank ℓ)
        (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none)
        K Δ qep).finish
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) 0 := by
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp
  exact SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl hR_aux (fun _ _ _ => trivial))
    (fun aux ρs h => hS aux ρs h)

/-- Call-site certificate for the single uniform-bit sampler macro `smDFSampMacro .bit`
(`Comp.sample UniformSamplerTag.bool .unit`). -/
private theorem sampCert_bit (Γ : List (Ty (smDFSrcSig ℓ Pt))) {Bs : ℕ}
    (hWs : Wd.s UniformSamplerTag.bool () ≤ Bs) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun _ : Env (.unit :: mapCtx (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort
        (smDFAuxT ℓ Pt) Γ) => True)
      (liftReC C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (callMacroAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).fSort (smDFAuxT ℓ Pt) Γ
          ((smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro SMSamp.bit)))
      (fun _ _ => True) Bs := by
  refine (Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.SessOK.liftRe_sample_bool
    (A := A) (Wd := Wd) (enc := aEnc ℓ Pt) (Be := 0) (Bs := Bs) .unit rfl
    (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hWs⟩)
    (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)

/-- **Init phase `SrcOK` for `simInitCDF`** (`DeliverForge.lean:200`), parametric over any
sampler weight `Wd.s UniformSamplerTag.bool () ≤ Bs`. Samples `b ← sample SMSamp.bit ()` and
returns `((), mirrorEnc { st := fun _ => (), b := b })`. -/
theorem srcOK_simInitCDF
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {Bs : ℕ} (hWs : Wd.s UniformSamplerTag.bool () ≤ Bs)
    (R : (smDFAuxT ℓ Pt).denote → Env [.unit] → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env [.unit] →
      (Ty.prod .unit mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (hR_aux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B))
    (hS : ∀ aux ρs (b : Bool), R aux ρs →
      S aux ρs ((), mirrorEnc (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) ({ st := fun _ => (), b := b }))) :
    SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      simInitCDF
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) Bs := by
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp
  have hFit0 : MainSecurity.Fits w 0 := Nat.pos_of_ne_zero (by positivity)
  unfold simInitCDF
  refine SrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (show (0 + Bs) + 0 ≤ Bs by omega)
  refine SrcOK.bind_src (Sa := fun _ _ _ => True) ?_ ?_
  · refine Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.SrcOK.sample_of_call
      (Q := SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R (fun _ _ _ => True))
      (SPre := fun _ _ => True) (SPost := fun _ _ _ => True) SMSamp.bit
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R (fun _ _ _ => True))
      (lExprOK_srcLeaf L
        (srcLeaf_noOps idOf OpOK hOp (.unit : Expr (fig8SmOpsShallow ℓ Pt) [.unit] .unit)
          rfl hR_aux (fun _ _ _ => trivial))
        _ (fun aux ρs hR => ⟨aux, ρs, (), rfl, hR, rfl, trivial⟩))
      (sampCert_bit [.unit] hWs)
      (fun _ _ _ _ => trivial)
      (fun _ _ y hP _ _ => by
        obtain ⟨aux, ρs, rfl, hR⟩ := hP
        exact ⟨aux, ρs, y, rfl, hR, rfl, trivial⟩)
  · refine SrcOK.ret_src L
      (srcLeaf_noOps idOf OpOK hOp _ opsAll_mMk_init
        (fun aux _ h => hR_aux aux _ h.1)
        (fun _ ρs _ => srcFitsW_mMk_init hFit0 ρs))
      (fun aux ρs h => by
        cases ρs with
        | cons b ρ₀ =>
          cases ρ₀ with
          | cons u ρn =>
            cases ρn; cases u
            rw [eval_mMk_init]
            exact hS aux (.cons () .nil) b h.1)

/-- Convenience `MirrorReach` postcondition version of `srcOK_simInitCDF`: the initial mirror
state satisfies `MirrorReach MsgOK CtOK capNat qep qFuel qFuel st`. -/
theorem srcOK_simInitCDF_reach
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {Bs : ℕ} (hWs : Wd.s UniformSamplerTag.bool () ≤ Bs)
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    (capNat qep qFuel : ℕ)
    (R : (smDFAuxT ℓ Pt).denote → Env [.unit] → Prop)
    (hR_aux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B)) :
    SrcOK Kml decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      simInitCDF
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R
        (fun _ _ (v : (Ty.prod .unit mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote) =>
          ∃ st, v.2 = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel qFuel st)) Bs :=
  srcOK_simInitCDF idOf OpOK hOp hWs R
    (fun _ _ (v : (Ty.prod .unit mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote) =>
      ∃ st, v.2 = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel qFuel st)
    hR_aux fun _ _ b _ =>
      ⟨{ st := fun _ => (), b := b }, rfl, MirrorReach.init b⟩

/-- Exact-weight `sessDynKit` instance of `srcOK_simInitCDF`: **`Bs = 6`**. -/
theorem srcOK_simInitCDF_sessDynKit
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (Mm : RAMMacros)
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0)) A)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C Kml Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    (capNat qep qFuel : ℕ)
    (R : (smDFAuxT ℓ Pt).denote → Env [.unit] → Prop)
    (hR_aux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B)) :
    SrcOK Kml decT hw0 (aEnc ℓ Pt) A (sessDynKit hw64 hw192 Mm hfin qc).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      simInitCDF
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R
        (fun _ _ (v : (Ty.prod .unit mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote) =>
          ∃ st, v.2 = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel qFuel st)) 6 :=
  srcOK_simInitCDF_reach idOf OpOK hOp (le_rfl) capNat qep qFuel R hR_aux

end Core

/-! ## 4. Sanity corollary wiring the 4/6 landed handlers (`ch`, `ij`, `cr`, `df`) -/

section PartialSanity

/-- Head element `envHd ρ` equals lookup at `Var.zero`. -/
theorem envHd_eq_get0 {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    envHd ρ = ρ.get .zero := by
  cases ρ; rfl

/-- Looking up `vsTr` in `handleCtxTr` agrees with looking up `s` in `[mirrorTy, smDFQ]`. -/
theorem get_vsTr {ℓ : ℕ} {Pt : Type} (ρ : Env (handleCtxTr ℓ Pt)) :
    ρ.get (vsTr ℓ Pt) = (handleBaseTr ρ).get .zero := by
  cases ρ with | cons _ r₁ => cases r₁ with | cons _ r₂ => cases r₂ with | cons _ r₃ =>
    cases r₃ with | cons _ r₄ => cases r₄ with | cons _ r₅ => rfl

/-- Looking up `vsCh` in `handleCtxCh` agrees with looking up `s` in `[mirrorTy, smDFQ]`. -/
theorem get_vsCh {ℓ : ℕ} {Pt : Type} (ρ : Env (handleCtxCh ℓ Pt)) :
    ρ.get (vsCh ℓ Pt) = (handleBaseCh ρ).get .zero := by
  cases ρ with | cons _ r₁ => cases r₁ with | cons _ r₂ => cases r₂ with | cons _ r₃ =>
    cases r₃ with | cons _ r₄ => cases r₄ with | cons _ r₅ => rfl

/-- Looking up `vsDl` in `handleCtxDl` agrees with looking up `s` in `[mirrorTy, smDFQ]`. -/
theorem get_vsDl {ℓ : ℕ} {Pt : Type} (ρ : Env (handleCtxDl ℓ Pt)) :
    ρ.get (vsDl ℓ Pt) = (handleBaseDl ρ).get .zero := by
  cases ρ with | cons _ r₁ => cases r₁ with | cons _ r₂ => cases r₂ with | cons _ r₃ =>
    cases r₃ with | cons _ r₄ => rfl

/-- Looking up `vsIj` in `handleCtxIj` agrees with looking up `s` in `[mirrorTy, smDFQ]`. -/
theorem get_vsIj {ℓ : ℕ} {Pt : Type} (ρ : Env (handleCtxIj ℓ Pt)) :
    ρ.get (vsIj ℓ Pt) = (handleBaseIj ρ).get .zero := by
  cases ρ with | cons _ r₁ => cases r₁ with | cons _ r₂ => cases r₂ with | cons _ r₃ => rfl

/-- Looking up `vsCr` in `handleCtxCr` agrees with looking up `s` in `[mirrorTy, smDFQ]`. -/
theorem get_vsCr {ℓ : ℕ} {Pt : Type} (ρ : Env (handleCtxCr ℓ Pt)) :
    ρ.get (vsCr ℓ Pt) = (handleBaseCr ρ).get .zero := by
  cases ρ with | cons _ r₁ => cases r₁ with | cons _ r₂ => rfl

/-- Looking up `vsDf` in `handleCtxDf` agrees with looking up `s` in `[mirrorTy, smDFQ]`. -/
theorem get_vsDf {ℓ : ℕ} {Pt : Type} (ρ : Env (handleCtxDf ℓ Pt)) :
    ρ.get (vsDf ℓ Pt) = (handleBaseDf ρ).get .zero := by
  cases ρ with | cons _ r₁ => rfl

end PartialSanity

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerStitch
