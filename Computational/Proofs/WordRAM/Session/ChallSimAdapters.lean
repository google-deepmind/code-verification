/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimHandlers  -- proof-setup: allow-public-import SmHandlerCerts, SmQOk, smHandleBudget appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8SimPkg appears in exported types
import Computational.Proofs.WordRAM.Session.SessKitSOK
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.LibsignalCli.HeadlineSession

/-!
# Adapter wrapper & `Fig8SimPkg` constructors for `challSim` (#40) & `privRedB` (#41) (`ChallSimAdapters`, C7B)

**Not trusted.** Lifts the source-level `SrcOK` proofs of `ChallSimHandlers` through:

1. `compilePureAuxRed (smPureAuxBundle …) (smToFig8Adapters …)` using
   `SessKitSOK.kitSOK_compilePureAuxRed_{init,handle,finish}` (the 6 adapter expressions are all
   `LiftQFree`; only `fig8SplitIn` performs any pure ops — two `idKeyLitExpr` calls of fixed
   32-byte length).
2. `SmSrcOutOk_to_fig8RMatch`: shows `fig8AdaptR` turns `SmSrcOutOk w n q ((smCodec …).qenc t) sr`
   into `Fig8RMatch t r ∧ Fig8ROutBound w n q r` across all 5 query tags (`.tr`, `.ch`, `.dl`,
   `.ij`, `.cr`).
3. `compileSmAtomic`: lifts `guardRed (ℓ < 10 ^ 6) … .unit (.inl .none) (.bool false)` via
   `Fig8SimPkg.guardRed` + `dummyRed_inlNone_fig8SimPkg`.
4. `v1SessionRedsHaltedClamped.fig8.{challSim,privRedB i}`: unfolds the epoch clamp
   `qep_c := min qep (q + 4)` (using `Fig8SimPkg.ite` + `dummyFig8SmRed_fig8SimPkg` when
   `i ≥ qep_c + 1`), producing fully parametric **`Fig8SimPkg`** constructors for both
   **#40 (`challSim`)** and **#41 (`privRedB i`)**.

Zero dependence on `Fig8RedParamsInst` constants; zero `sorry`/`admit`/`axiom`.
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
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.SM (challSimProg mirrorEnc mirrorTy privRedBProg
  smCodec smIface)
open CryptoVerification.E2E (Bytes toU8 vecU8 v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig fig8CtV fig8SmCodec fig8SmIface fig8StV IdKey)

namespace Computational.Proofs.WordRAM.Session.ChallSimAdapters

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr opPure)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callAdaptR callAdaptR_eval
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8AdaptQ
  fig8AdaptQ_eval_sm fig8AdaptR fig8SplitIn fig8SplitIn_eval smToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (compileSmAtomic fig8SmOpsShallow
  smPureAuxBundle)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimEqCt (SmSrcSig)
open Computational.Proofs.WordRAM.Session.ChallSimHandlerLib (mirrorValFitsW_of_reach
  toVal_surj_sm)
open Computational.Proofs.WordRAM.Session.ChallSimHandlers (SmAuxT SmHandlerCerts SmQOk SmSQ
  SmSR SmSrcIface SmSrcOutOk challSim_finish_srcOK privRedB_finish_srcOK simHandleC_srcOK
  simInitC_srcOK smHandleBudget)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprOps_fig8AdaptQ exprOps_fig8AdaptR
  exprOps_fig8SplitIn exprOps_smOpMacro fig8RedsInst_challSim_redOps
  fig8RedsInst_privRedB_redOps redOps_compilePureAuxRed sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK LiftQFree
  dummyFig8SmRed_fig8SimPkg dummyRed_inlNone_fig8SimPkg exprFitsW_liftReX exprWork_liftReX
  liftReC_ret_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8ROutBound_inl_none fig8ROutBound_inr_inl_none fig8ROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)
open Computational.Proofs.WordRAM.Session.SessKitSOK (envTake2 envTake3
  kitSOK_compilePureAuxRed_finish kitSOK_compilePureAuxRed_handle
  kitSOK_compilePureAuxRed_init)

/-! ## 1. `LiftQFree`, `exprFitsW`, and `exprWork` for `smToFig8Adapters` -/

section Adapters

variable {ℓ w n q qep B₀ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (idOf : Party → IdentityKey)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_fig8SplitIn :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) := by
  rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_fig8AdaptQ {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (fig8SmCodec ℓ Pt).Q)
    (he : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam e) :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (.letE e (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam))) := by
  dsimp only [LiftQFree, liftReX, fig8AdaptQ, Expr.wkTop1, Expr.renameM, inlOpsE] at he ⊢
  simpa [Computational.Proofs.ReductionDsl.OpQuery.qFree] using he

/-- Fast Boolean check that an `Expr` uses **zero** `.op`/numeric/list-op nodes (pure structural
routing only). Gives `exprFitsW` and `exprWork = 0` in O(|AST|) with zero case blowup. -/
private def isWireExpr {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none => true
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a => isWireExpr a
  | _, _, .pair a b | _, _, .letE a b => isWireExpr a && isWireExpr b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      isWireExpr c && isWireExpr a && isWireExpr b
  | _, _, _ => false

private theorem exprFitsW_of_isWire {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      isWireExpr e = true → exprFitsW w enc e ρ
  | _, _, .var _, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .bool _, _, _ => trivial
  | _, _, .none, _, _ => trivial
  | _, _, .fst a, ρ, h => exprFitsW_of_isWire a ρ h
  | _, _, .snd a, ρ, h => exprFitsW_of_isWire a ρ h
  | _, _, .inl a, ρ, h => exprFitsW_of_isWire a ρ h
  | _, _, .inr a, ρ, h => exprFitsW_of_isWire a ρ h
  | _, _, .some a, ρ, h => exprFitsW_of_isWire a ρ h
  | _, _, .pair a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isWire a ρ h.1, exprFitsW_of_isWire b ρ h.2⟩
  | _, _, .letE a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isWire a ρ h.1, exprFitsW_of_isWire b (.cons (a.eval ρ) ρ) h.2⟩
  | _, _, .ite c a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isWire c ρ h.1.1, ?_⟩
      cases c.eval ρ
      · exact exprFitsW_of_isWire b ρ h.2
      · exact exprFitsW_of_isWire a ρ h.1.2
  | _, _, .caseOpt c a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isWire c ρ h.1.1, ?_⟩
      cases c.eval ρ with
      | none => exact exprFitsW_of_isWire a ρ h.1.2
      | some v => exact exprFitsW_of_isWire b (.cons v ρ) h.2
  | _, _, .caseSum c a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isWire c ρ h.1.1, ?_⟩
      cases c.eval ρ with
      | inl v => exact exprFitsW_of_isWire a (.cons v ρ) h.1.2
      | inr v => exact exprFitsW_of_isWire b (.cons v ρ) h.2

private theorem exprWork_of_isWire {S : Sig} {O : Ops S}
    (opW : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      isWireExpr e = true → exprWork opW e ρ = 0
  | _, _, .var _, _, _ => rfl
  | _, _, .unit, _, _ => rfl
  | _, _, .bool _, _, _ => rfl
  | _, _, .none, _, _ => rfl
  | _, _, .fst a, ρ, h => exprWork_of_isWire opW a ρ h
  | _, _, .snd a, ρ, h => exprWork_of_isWire opW a ρ h
  | _, _, .inl a, ρ, h => exprWork_of_isWire opW a ρ h
  | _, _, .inr a, ρ, h => exprWork_of_isWire opW a ρ h
  | _, _, .some a, ρ, h => exprWork_of_isWire opW a ρ h
  | _, _, .pair a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      simp [exprWork, exprWork_of_isWire opW a ρ h.1, exprWork_of_isWire opW b ρ h.2]
  | _, _, .letE a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      simp [exprWork, exprWork_of_isWire opW a ρ h.1,
        exprWork_of_isWire opW b (.cons (a.eval ρ) ρ) h.2]
  | _, _, .ite c a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_isWire opW c ρ h.1.1,
        exprWork_of_isWire opW a ρ h.1.2, exprWork_of_isWire opW b ρ h.2]
      rfl
  | _, _, .caseOpt c a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_isWire opW c ρ h.1.1, Nat.zero_add]
      cases c.eval ρ with
      | none => exact exprWork_of_isWire opW a ρ h.1.2
      | some v => exact exprWork_of_isWire opW b (.cons v ρ) h.2
  | _, _, .caseSum c a b, ρ, h => by
      simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_isWire opW c ρ h.1.1, Nat.zero_add]
      cases c.eval ρ with
      | inl v => exact exprWork_of_isWire opW a (.cons v ρ) h.1.2
      | inr v => exact exprWork_of_isWire opW b (.cons v ρ) h.2

omit [BitCodec Pt] [SampleableType Pt] in
private theorem isWire_liftReX_adaptQ {Γ : List (Ty (atomicSig ℓ Pt))}
    (v : Var Γ (fig8SmCodec ℓ Pt).Q) :
    isWireExpr (liftReX C K Dh encPt encT decT lam
      (.letE (.var v) (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)))) = true := by
  rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem isWire_adaptQ {Γ : List (Ty (atomicSig ℓ Pt))}
    (v : Var Γ (fig8SmCodec ℓ Pt).Q) :
    isWireExpr (.letE (.var v) (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam))) = true := by
  rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem isWire_liftReX_adaptR_pair {a b c d : Ty (atomicSig ℓ Pt)} :
    isWireExpr (liftReX C K Dh encPt encT decT lam
      (Expr.pair (Γ := [(.prod (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)) a), b, c, d,
          .prod a (SmAuxT ℓ Pt), (fig8SmCodec ℓ Pt).Q])
        (.letE (.fst (.var .zero))
          (callAdaptR (a := .prod (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)) a)
            (b := b) (c := c) (d := d) (e := .prod a (SmAuxT ℓ Pt))
            (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))) = true := by
  rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem isWire_adaptR_pair {a b c d : Ty (atomicSig ℓ Pt)} :
    isWireExpr
      (Expr.pair (Γ := [(.prod (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)) a), b, c, d,
          .prod a (SmAuxT ℓ Pt), (fig8SmCodec ℓ Pt).Q])
        (.letE (.fst (.var .zero))
          (callAdaptR (a := .prod (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)) a)
            (b := b) (c := c) (d := d) (e := .prod a (SmAuxT ℓ Pt))
            (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))) = true := by
  rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_fig8AdaptR_pair {a b c d : Ty (atomicSig ℓ Pt)} :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (Expr.pair (Γ := [(.prod (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)) a), b, c, d,
          .prod a (SmAuxT ℓ Pt), (fig8SmCodec ℓ Pt).Q])
        (.letE (.fst (.var .zero))
          (callAdaptR (a := .prod (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)) a)
            (b := b) (c := c) (d := d) (e := .prod a (SmAuxT ℓ Pt))
            (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))) := by
  rfl

private theorem fits_of_lt_64 {x : ℕ} (hw64 : 64 ≤ w) (hx : x < 2 ^ 64) : Fits w x :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hw64)

private theorem enc_u8List_len (bs : List UInt8) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_pbytes_length bs

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem enc_idKey_len (ik : IdentityKey) :
    (aEnc ℓ Pt ReductionDsl.AtomicSort.idKey ik).length = 256 := by
  rcases ik with ⟨pk⟩
  simp [aEnc, BitCodec.encode]

private theorem vecU8_len32 (ik : IdentityKey) :
    (vecU8 ik.publicKey.bytes).length = 32 := by
  simp [vecU8, toU8, ik.publicKey.bytes.toList_length]

omit [SampleableType Pt] in
private theorem idKeyLitExpr_fits (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (ik : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt)
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam ik) ρ := by
  have hl : (vecU8 ik.publicKey.bytes).length = 32 := vecU8_len32 ik
  have hp : (aEnc ℓ Pt (.pbytes 32) (vecU8 ik.publicKey.bytes)).length = 289 := by
    change (BitCodec.encode (vecU8 ik.publicKey.bytes)).length = 289
    rw [enc_u8List_len, hl]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩
  · show Fits w (aEnc ℓ Pt (.pbytes 32) (vecU8 ik.publicKey.bytes)).length
    rw [hp]; exact fits_of_lt_64 hw64 (by norm_num)
  · apply fits_of_lt_64 hw64
    change 16 * w * ((1 + ((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1) + 1) < 2 ^ 64
    rw [hl]; omega
  · have hlenIk : (aEnc ℓ Pt ReductionDsl.AtomicSort.idKey
        ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).eval (.inl (.inl .idKeyOfPbytes))
          ((opPure ℓ Pt C Dh encPt encT lam (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) .unit).eval ρ))).length = 256 :=
      enc_idKey_len _
    exact fits_of_lt_64 hw64 (hlenIk.symm ▸ (by norm_num : 256 < 2 ^ 64))
  · apply fits_of_lt_64 hw64
    change 16 * w * ((((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1 + 2) + 1) < 2 ^ 64
    rw [hl]; omega

/-- Helper turning any `LiftQFree` expression `e` into `SessOK` of `kitLiftE e`. -/
private theorem sessOK_kitLiftE_qFree {hw0 : 0 < w}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam e)
    (hfit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → Q ρ (e.eval ρ))
    (hwork : ∀ ρ, P ρ →
      exprWork Wd.f (liftReX C K Dh encPt encT decT lam e) ρ ≤ B) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kitLiftE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e) Q B := by
  have heq : kitLiftE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e =
      .ret (liftReX C K Dh encPt encT decT lam e) :=
    liftReC_ret_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e hq
  rw [heq]
  exact SessOK.ret A Wd
    (fun ρ hP _ => (exprFitsW_liftReX C K Dh encPt encT decT lam (aEnc ℓ Pt) e ρ).mpr (hfit ρ hP))
    (fun ρ hP _ => by rw [liftReX_eval]; exact hpost ρ hP)
    (fun ρ hP _ => hwork ρ hP)

omit [SampleableType Pt] in
/-- On every pure `fig8SmCodec` query/response pair `(t, r₁)`, `SmSrcOutOk` pushes through
`fig8AdaptR` into `Fig8RMatch t r ∧ Fig8ROutBound w n q r`. -/
theorem smSrcOutOk_adaptR (t : (Fig8G Pt ℓ).Domain)
    (r₁ : (SmSR ℓ Pt).denote)
    (h : SmSrcOutOk (ℓ := ℓ) (Pt := Pt) w n q
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t) r₁) :
    let r₂ := (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
      (.cons (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (SmSR ℓ Pt) r₁) (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
    Fig8RMatch t r₂ ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r₂ := by
  rcases t with (((⟨p, m, r⟩ | ⟨p, m₀, m₁, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · rcases r₁ with (((ct? | _) | _) | _) | _ <;> try exact False.elim h
    refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
    cases ct? <;> exact h
  · rcases r₁ with (((_ | ct?) | _) | _) | _ <;> try exact False.elim h
    refine ⟨Or.inr (Or.inr (Or.inr trivial)), ?_⟩
    cases ct? <;> exact h
  · rcases r₁ with ((_ | rr?) | _) | _ <;> try exact False.elim h
    exact ⟨Or.inr (Or.inr (Or.inr trivial)), h⟩
  · rcases r₁ with (_ | rr?) | _ <;> try exact False.elim h
    exact ⟨Or.inr (Or.inr (Or.inr trivial)), h⟩
  · rcases r₁ with _ | st? <;> try exact False.elim h
    rcases h with ⟨hbd, htail⟩
    cases st? with
    | none =>
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbd⟩
    | some st =>
        refine ⟨Or.inr (Or.inr (Or.inr ?_)), hbd⟩
        exact htail _ _ _ _ _ _ _ rfl

/-- Constant dynamic work bound on `fig8SplitIn` under `sessDynKit`. -/
theorem fig8SplitIn_work_sessDynKit_le {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (ρ : Env [.unit]) :
    exprWork (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
      (liftReX C K Dh encPt encT decT lam (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam)) ρ ≤
      2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) := by
  let fW := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
  have hlen : ∀ (ik : IdentityKey), (vecU8 ik.publicKey.bytes).length = 32 := vecU8_len32
  simp only [fig8SplitIn, idKeyLitExpr, liftReX, inlOpsE, opPure, exprWork,
    Expr.eval, Nat.zero_add]
  have h1 : ∀ (ik : IdentityKey),
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
        (.inl (.inl (.inl (.inl (.pbytesLit 32 (vecU8 ik.publicKey.bytes)))))) () ≤
        1377 * 64 + 1377 * 32 := by
    intro ik
    have hl := hlen ik
    change 1377 * (32 + (vecU8 ik.publicKey.bytes).length) +
      1377 * (1 + ((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1) ≤ _
    rw [hl]
    omega
  have h2 : ∀ (bs : List UInt8), bs.length = 32 →
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
        (.inl (.inl (.inl (.inl .idKeyOfPbytes)))) bs ≤
        1377 * 33 + 1377 * 32 := by
    intro bs hbs
    change 1377 * 33 + 1377 * ((bs.length + 31) / 32 + 1 + 2) ≤ _
    rw [hbs]
    omega
  have ha1 := h1 (idOf .A)
  have hb1 := h1 (idOf .B)
  have ha2 := h2 (vecU8 (idOf .A).publicKey.bytes) (hlen (idOf .A))
  have hb2 := h2 (vecU8 (idOf .B).publicKey.bytes) (hlen (idOf .B))
  have hevA : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).eval
      (.inl (.inl (.inl (.inl (.pbytesLit 32 (vecU8 (idOf .A).publicKey.bytes)))))) () =
      vecU8 (idOf .A).publicKey.bytes := rfl
  have hevB : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).eval
      (.inl (.inl (.inl (.inl (.pbytesLit 32 (vecU8 (idOf .B).publicKey.bytes)))))) () =
      vecU8 (idOf .B).publicKey.bytes := rfl
  rw [hevA, hevB]
  omega

/-- Lifted compiled state invariant tying the `compilePureAuxRed` product state `(s_mir, aux)` to
`MirrorReach` at remaining fuel `k` with `aux = (idOf .A, idOf .B)`. -/
@[expose] def SmReach (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (B₀ qep q : ℕ) (k : ℕ)
    (s : (Ty.prod (mapTy (fSortSM ℓ Pt)
        (mirrorTy (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
          (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
          (C := Fig8C Pt)))
        (SmAuxT ℓ Pt)).denote) : Prop :=
  s.2 = (idOf .A, idOf .B) ∧
    ∃ st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt),
      s.1 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        mirrorTy (mirrorEnc st) ∧
      MirrorReach MsgOK CtOK B₀ qep q k st

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_smAux (hw64 : 64 ≤ w) (ikA ikB : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) (SmAuxT ℓ Pt) (ikA, ikB) := by
  refine ⟨?_, ?_⟩
  · show Fits w (aEnc ℓ Pt .idKey ikA).length
    rw [enc_idKey_len]; exact fits_of_lt_64 hw64 (by norm_num)
  · show Fits w (aEnc ℓ Pt .idKey ikB).length
    rw [enc_idKey_len]; exact fits_of_lt_64 hw64 (by norm_num)

/-- Lift `SessOK` across an existential precondition `∃ x, P x ρ` sharing a common budget `B`. -/
private theorem sessOK_exists {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {α : Sort _} {P : α → Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ x, SessOK w enc A Wd (P x) cm Q B) :
    SessOK w enc A Wd (fun ρ => ∃ x, P x ρ) cm Q B where
  fits ρ hP hρ := let ⟨x, hx⟩ := hP; (h x).fits ρ hx hρ
  post ρ hP hρ y hy := let ⟨x, hx⟩ := hP; (h x).post ρ hx hρ y hy
  dyn ρ hP hρ := let ⟨x, hx⟩ := hP; (h x).dyn ρ hx hρ

/-- Unbundled source reduction (`challSimProg` for `none`, `privRedBProg i` for `some i`). -/
@[expose] noncomputable def smSrcRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (q qep : ℕ) : Option ℕ →
    CostedReduction (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool
  | none => challSimProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
      (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
      (receive := fun _ _ _ => none)
      (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
      (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
      (φ := fun _ => none) (stSort := .st)
      (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
      q (2 + 1) qep
  | some i => privRedBProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
      (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
      (receive := fun _ _ _ => none)
      (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
      (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
      (φ := fun _ => none) (stSort := .st)
      (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
      q (2 + 1) qep i

private noncomputable def smGen_fig8SimPkg
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
    {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop}
    {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
    {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp xI xS xF : ℕ}
    (hc : SmHandlerCerts (n := n) (q := q) (qep := qep) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W idOf MsgOK CtOK QTrOk QChOk QDlOk QIjOk
      QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t))
    (initC : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) [.unit] (.prod .unit mirrorTy))
    (handleC : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
      [mirrorTy, SmSQ ℓ Pt] (.prod (SmSR ℓ Pt) mirrorTy))
    (finishC : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) [mirrorTy, .bool] .bool)
    (hInitS : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B)))
      (kitLiftC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) initC))
      (SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
        (fun _ _ v => ∃ st, v.2 = mirrorEnc st ∧ MirrorReach MsgOK CtOK B₀ qep q q st))
      Bsmp)
    (hHandleS : ∀ (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)),
      MirrorReach MsgOK CtOK B₀ qep q (k + 1) st → ∀ (sq : (SmSQ ℓ Pt).denote),
      SmQOk QTrOk QChOk QDlOk QIjOk QCrOk sq →
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
          (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
            aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq))
        (kitLiftC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) handleC))
        (SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
          (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
            aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq)
          (fun _ _ v =>
            SmSrcOutOk (ℓ := ℓ) (Pt := Pt) w n q sq v.1 ∧
            ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st'))
        xS)
    (hFinishS : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)))
      (kitLiftC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) finishC))
      (SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B))
        (fun _ _ _ => True))
      0)
    (hxI : 2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + Bsmp ≤ xI) :
    let Rsrc : CostedReduction (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
        (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
        (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt))
        .unit .unit .bool .bool :=
      { σ := mirrorTy, init := initC, handle := handleC, finish := finishC }
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
        (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc) := by
  intro Rsrc
  let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  let Ad := smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  let Bsplit := 2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32)
  have hOps₀ : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (fun o => Computational.Proofs.WordRAM.Session.Fig8ExtCode.fig8UnliftedOpB o = true)
      (compilePureAuxRed M Ad Rsrc) :=
    redOps_compilePureAuxRed M Ad Rsrc
      exprOps_smOpMacro (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn idOf) (by trivial) exprOps_fig8AdaptQ exprOps_fig8AdaptR
      (by trivial) (by trivial)
  refine Fig8SimPkg.of_sessOK hw64 hw192 hfin qc (compilePureAuxRed M Ad Rsrc) hOps₀
    (SmReach idOf MsgOK CtOK B₀ qep q) hQinVal
    (fun _ s _ ⟨haux, st, hst, hmr⟩ =>
      ⟨by rw [hst]; exact mirrorValFitsW_of_reach hMsgFit hCtFit hc.reg hmr,
       by rw [haux]; exact valFitsW_smAux hw64 _ _⟩) ?_ ?_ ?_
  -- init
  · exact (kitSOK_compilePureAuxRed_init (I := fig8SmIface ℓ Pt) M Ad Rsrc
      (Pin := fun _ => True)
      (P₁ := fun ρ => envHd ρ = ((), (idOf .A, idOf .B)))
      (P₂ := fun ρ => envHd ρ = (idOf .A, idOf .B))
      (P₃ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (B₁ := Bsplit) (B₂ := 0) (B₃ := 0) (Bc := Bsmp) (B₄ := 0)
      (sessOK_kitLiftE_qFree (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam)
        (qFree_fig8SplitIn idOf)
        (fun ρ _ => ⟨trivial, idKeyLitExpr_fits hw64 hw192 (idOf .A) ρ,
          idKeyLitExpr_fits hw64 hw192 (idOf .B) ρ⟩)
        (fun ρ _ => by cases ρ; exact fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
        (fun ρ _ => fig8SplitIn_work_sessDynKit_le idOf hfin qc ρ))
      (sessOK_kitLiftE_qFree (.snd (.var .zero)) rfl
        (fun _ _ => trivial)
        (fun ρ h => by cases ρ; simpa [Expr.eval, envHd] using congrArg Prod.snd h)
        (fun _ _ => le_rfl))
      (sessOK_kitLiftE_qFree (.fst (.var (.succ .zero))) rfl
        (fun _ _ => trivial) (fun _ h => h) (fun _ _ => le_rfl))
      hInitS
      (fun ρ h => by
        rcases ρ with _ | ⟨x, _ | ⟨aux, _⟩⟩
        exact ⟨aux, .cons () .nil, by rcases x; rfl, h⟩)
      (sessOK_kitLiftE_qFree _ rfl
        (fun _ _ => by dsimp [exprFitsW, Ad, smToFig8Adapters, Expr.wkTop1, Expr.renameM]; trivial)
        (fun ρ ⟨hP₃, aux, ρs, v, hEq, hR, hv, st, hst, hmr⟩ => by
          rcases ρ with _ | ⟨r0, _ | ⟨r1, _ | ⟨aux', _⟩⟩⟩
          have hR0 : r0.2 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
              (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st) := by
            have hv2 : r0.2 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy v.2 := congrArg Prod.snd hv
            rw [hv2, hst]
          exact ⟨hP₃, st, hR0, hmr⟩)
        (fun _ _ => le_rfl))).conseq (fun _ _ => trivial) (fun _ _ _ h => h) (by omega)
  -- handle
  · intro k hk t ht
    let sq := (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) Unit (Fig8C Pt)).qenc t
    have hsq : SmQOk QTrOk QChOk QDlOk QIjOk QCrOk sq := hQinOk t ht
    exact (sessOK_exists fun st => sessOK_exists fun (hmr : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st) =>
      kitSOK_compilePureAuxRed_handle (I := fig8SmIface ℓ Pt) M Ad Rsrc
        (Pin := fun ρ =>
          (envHd ρ).2 = (idOf .A, idOf .B) ∧
          (envHd ρ).1 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
            (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st) ∧
          envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
        (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧
          (envHd (envTl ρ)).1 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
            (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st) ∧
          envHd (envTl (envTl ρ)) = (fig8SmCodec ℓ Pt).qenc t)
        (P₂ := fun ρ => envHd ρ = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
            (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) sq ∧
          envHd (envTl ρ) = (idOf .A, idOf .B) ∧
          (envHd (envTl (envTl ρ))).1 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
            (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st) ∧
          envHd (envTl (envTl (envTl ρ))) = (fig8SmCodec ℓ Pt).qenc t)
        (P₃ := fun ρ => envHd ρ = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
            (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st) ∧
          envHd (envTl ρ) = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
            (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) sq ∧
          envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧
          envHd (envTl (envTl (envTl (envTl ρ)))) = (fig8SmCodec ℓ Pt).qenc t)
        (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := xS) (B₄ := 0)
        (sessOK_kitLiftE_qFree (.snd (.var .zero)) rfl
          (fun _ _ => trivial)
          (fun ρ h => by
            rcases ρ with _ | ⟨x, _ | ⟨y, _⟩⟩
            exact h)
          (fun _ _ => le_rfl))
        (sessOK_kitLiftE_qFree _ (qFree_fig8AdaptQ _ rfl)
          (fun ρ _ => exprFitsW_of_isWire _ ρ (isWire_adaptQ _))
          (fun ρ ⟨ha, hs, hq⟩ => by
            rcases ρ with _ | ⟨a, _ | ⟨s, _ | ⟨q', _⟩⟩⟩
            have hq' : q' = (fig8SmCodec ℓ Pt).qenc t := hq
            refine ⟨?_, ha, hs, hq⟩
            change (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)).eval (.cons q' _) = _
            rw [Expr.wkTop1_eval, hq']
            exact fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam t)
          (fun ρ _ => Nat.le_of_eq (exprWork_of_isWire _ _ ρ (isWire_liftReX_adaptQ _))))
        (sessOK_kitLiftE_qFree (.fst (.var (.succ (.succ .zero)))) rfl
          (fun _ _ => trivial)
          (fun ρ ⟨hq', ha, hs, hq⟩ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            exact ⟨hs, hq', ha, hq⟩)
          (fun _ _ => le_rfl))
        (hHandleS k st hmr sq hsq)
        (fun ρ ⟨hs, hq', ha, _⟩ => by
          rcases ρ with _ | ⟨s, _ | ⟨q', _ | ⟨a, _⟩⟩⟩
          have hs' : s = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
              (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st) := hs
          have hq'' : q' = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
              (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) sq := hq'
          have ha' : a = (idOf .A, idOf .B) := ha
          refine ⟨(idOf .A, idOf .B), .cons (mirrorEnc st) (.cons sq .nil), ?_, rfl, rfl, rfl⟩
          change Env.cons s (Env.cons q' (Env.cons a Env.nil)) =
            Env.cons (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st))
              (Env.cons (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                  (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) sq)
                (Env.cons (idOf .A, idOf .B) Env.nil))
          rw [hs', hq'', ha'])
        (sessOK_kitLiftE_qFree _ qFree_fig8AdaptR_pair
          (fun ρ _ => exprFitsW_of_isWire _ ρ (isWire_adaptR_pair (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam)))
          (fun ρ ⟨⟨_, _, ha, hq⟩, aux, ρs, v, hEq, hR, hv, hout, st', hst', hmr'⟩ => by
            rcases ρ with _ | ⟨r, _ | ⟨u1, _ | ⟨u2, _ | ⟨a', _ | ⟨u3, _ | ⟨q', rest⟩⟩⟩⟩⟩⟩
            cases rest
            have ha' : a' = (idOf .A, idOf .B) := ha
            have hq' : q' = (fig8SmCodec ℓ Pt).qenc t := hq
            have hv1 : r.1 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSR ℓ Pt) v.1 := congrArg Prod.fst hv
            have hv2 : r.2 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st') := by
              have h := congrArg Prod.snd hv
              change r.2 = toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy v.2 at h
              rw [h, hst']
            have hAdapt := smSrcOutOk_adaptR (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
              (lam := lam) t v.1 hout
            have hEval : (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval
                (.cons r.1 (.cons r (.cons u1 (.cons u2 (.cons a' (.cons u3 (.cons q' .nil))))))) =
                (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
                  (.cons (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
                      (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSR ℓ Pt) v.1)
                    (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) := by
              rw [callAdaptR_eval, hv1, hq']
            refine ⟨⟨ha', st', hv2, hmr'⟩, ?_, ?_⟩
            · change Fig8RMatch t ((callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval
                (.cons r.1 (.cons r (.cons u1 (.cons u2 (.cons a' (.cons u3 (.cons q' .nil))))))))
              rw [hEval]; exact hAdapt.1
            · change Fig8ROutBound w n q ((callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval
                (.cons r.1 (.cons r (.cons u1 (.cons u2 (.cons a' (.cons u3 (.cons q' .nil))))))))
              rw [hEval]; exact hAdapt.2)
          (fun ρ _ => Nat.le_of_eq (exprWork_of_isWire _ _ ρ
            (isWire_liftReX_adaptR_pair (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam)))))).conseq
      (fun ρ ⟨⟨haux, st, hst, hmr⟩, hqeq⟩ => ⟨st, hmr, haux, hst, hqeq⟩)
      (fun _ _ _ h => h) (by omega)
  -- finish
  · intro k _
    exact (kitSOK_compilePureAuxRed_finish (I := fig8SmIface ℓ Pt) M Ad Rsrc
      (Qout := fun _ _ => True)
      (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := 0) (B₄ := 0)
      (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B))
      (P₂ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (P₃ := fun ρ => envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (sessOK_kitLiftE_qFree (.snd (.var .zero)) rfl
        (fun _ _ => trivial)
        (fun ρ h => by rcases ρ with _ | ⟨x, _ | ⟨y, _⟩⟩; exact h.1)
        (fun _ _ => le_rfl))
      (sessOK_kitLiftE_qFree _ rfl
        (fun _ _ => by dsimp [exprFitsW, Ad, smToFig8Adapters, Expr.wkTop1, Expr.renameM]; trivial)
        (fun ρ h => h) (fun _ _ => le_rfl))
      (sessOK_kitLiftE_qFree (.fst (.var (.succ (.succ .zero)))) rfl
        (fun _ _ => trivial) (fun ρ h => h) (fun _ _ => le_rfl))
      hFinishS
      (fun ρ h => by
        rcases ρ with _ | ⟨s, _ | ⟨b, _ | ⟨aux, _⟩⟩⟩
        obtain ⟨s₁, rfl⟩ := toVal_surj_sm mirrorTy s
        exact ⟨aux, .cons s₁ (.cons b .nil), rfl, h⟩)
      (sessOK_kitLiftE_qFree _ rfl
        (fun _ _ => by dsimp [exprFitsW, Ad, smToFig8Adapters, Expr.wkTop1, Expr.renameM]; trivial)
        (fun _ _ => trivial) (fun _ _ => le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)

/-- Parametric **`Fig8SimPkg`** for **`compilePureAuxRed smPureAuxBundle smToFig8Adapters R`**
(shared between `challSimProg` via `realEpoch = none` and `privRedBProg` via `realEpoch = some i`). -/
noncomputable def smCore_fig8SimPkg
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
    {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop}
    {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
    {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp : ℕ}
    (hc : SmHandlerCerts (n := n) (q := q) (qep := qep) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W idOf MsgOK CtOK QTrOk QChOk QDlOk QIjOk
      QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t))
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    {xI xS xF : ℕ}
    (hxI : 2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + Bsmp ≤ xI)
    (hxS : smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank realEpoch ≤ xS) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
        (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (smSrcRed ℓ Pt q qep realEpoch)) := by
  cases realEpoch with
  | none =>
      exact smGen_fig8SimPkg idOf hw64 hw192 hfin qc hc hMsgFit hCtFit hQinVal hQinOk
        _ _ _ (simInitC_srcOK hc).sessOK
        (fun k st hmr sq hsq => ((simHandleC_srcOK hc none hEp k st hmr sq hsq).conseq
          (fun _ h => h) (fun _ _ _ h => h) hxS).sessOK)
        (challSim_finish_srcOK hc).sessOK hxI
  | some i =>
      exact smGen_fig8SimPkg idOf hw64 hw192 hfin qc hc hMsgFit hCtFit hQinVal hQinOk
        _ _ _ (simInitC_srcOK hc).sessOK
        (fun k st hmr sq hsq => ((simHandleC_srcOK hc (some i) hEp k st hmr sq hsq).conseq
          (fun _ h => h) (fun _ _ _ h => h) hxS).sessOK)
        (privRedB_finish_srcOK hc).sessOK hxI

/-- Full **`Fig8SimPkg`** for **`v1SessionRedsHaltedClamped.fig8.challSim` (#40)** from a
`SmHandlerCerts` certificate at `qep' := min qep (q + 4) + 1`. -/
noncomputable def clamped_challSim_fig8SimPkg
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (idA idB : IdentityKey)
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
    {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop}
    {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
    {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp xI xS xF : ℕ}
    (hc : SmHandlerCerts (n := n) (q := q) (qep := min qep (q + 4) + 1) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W (CryptoVerification.E2E.idsOf idA idB)
      MsgOK CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t))
    (hxI : 2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + Bsmp ≤ xI)
    (hxS : smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank none ≤ xS) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs with hqep
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    have hqeq : min qep (q + 4) = qep := min_eq_left hqep
    exact Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _
      (fun _ => smCore_fig8SimPkg _ hw64 hw192 hfin qc (by rw [hqeq] at hc; exact hc) hMsgFit hCtFit
        hQinVal hQinOk none (fun _ h => by cases h) hxI hxS)
      (fun _ => (dummyRed_inlNone_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
        Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    have hqeq : min qep (q + 4) = q + 4 := min_eq_right (by omega)
    exact Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _
      (fun _ => smCore_fig8SimPkg _ hw64 hw192 hfin qc (by rw [hqeq] at hc; exact hc) hMsgFit hCtFit
        hQinVal hQinOk none (fun _ h => by cases h) hxI hxS)
      (fun _ => (dummyRed_inlNone_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
        Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

/-- Full **`Fig8SimPkg`** for **`v1SessionRedsHaltedClamped.fig8.privRedB i` (#41)** from a
`SmHandlerCerts` certificate at `qep' := min qep (q + 4) + 1`. -/
noncomputable def clamped_privRedB_fig8SimPkg
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (idA idB : IdentityKey) (i : ℕ)
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
    {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop}
    {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
    {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp xI xS xF : ℕ}
    (hc : SmHandlerCerts (n := n) (q := q) (qep := min qep (q + 4) + 1) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W (CryptoVerification.E2E.idsOf idA idB)
      MsgOK CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c →
      ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t))
    (hiFit : i < min qep (q + 4) + 2 → Fits w i)
    (hxI : 2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + Bsmp ≤ xI)
    (hxS : smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank (some i) ≤ xS)
    (hi : qep ≤ q + 4 → i < qep + 2) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs with hqep
  · rw [v1SessionRedsHaltedRaw_eq]
    have hqeq : min qep (q + 4) = qep := min_eq_left hqep
    have hFit : Fits w i := hiFit (by rw [hqeq]; exact hi hqep)
    exact Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _
      (fun _ => smCore_fig8SimPkg _ hw64 hw192 hfin qc (by rw [hqeq] at hc; exact hc) hMsgFit hCtFit
        hQinVal hQinOk (some i) (fun _ h => by cases h; exact hFit) hxI hxS)
      (fun _ => (dummyRed_inlNone_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
        Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    have hqeq : min qep (q + 4) = q + 4 := min_eq_right (by omega)
    exact Fig8SimPkg.ite _
      (fun hlt => Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _
        (fun _ => smCore_fig8SimPkg _ hw64 hw192 hfin qc (by rw [hqeq] at hc; exact hc) hMsgFit hCtFit
          hQinVal hQinOk (some i) (fun _ h => by cases h; exact hiFit (by rw [hqeq]; omega)) hxI hxS)
        (fun _ => (dummyRed_inlNone_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
          Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)))
      (fun _ => (dummyFig8SmRed_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
        Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

end Adapters

end Computational.Proofs.WordRAM.Session.ChallSimAdapters
