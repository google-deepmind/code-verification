/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap, fig8DFQueryFit appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import dfChalAnsA_at appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, dfSessQueryCode_tight appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerPrimCap and dfSessQueryCode_tight appear in exported theorem signatures
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.WordRAM.Session.ChallSimDFDeliverDischarge
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerChallenge
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerCorrupt
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerDeliver
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerInjectDF
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerStitch
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerTransmit
import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach
import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime
import Computational.Proofs.WordRAM.Session.ChallSimDFOutP
import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts
import Computational.Proofs.WordRAM.Session.ChallSimDFReachVal
import Computational.Proofs.WordRAM.Session.KitDFSimBridge
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.SessKitSOK

/-!
# Complete concrete `DFSimPkg` assembly for `#53` `challSimDF` (`SESS-ODF-3`)

**Not trusted.** Stitches ALL 6 source-level handlers of `challSimDF'PaperProg` through
`ChallSimDFHandlerStitch` and `SessKitSOK.kitSOK_compilePureAuxRed_{init,handle,finish}`,
returning a closed `OuterDFDeliverForgeLift.DFSimPkg` for `(v1SessionRedsHaltedClamped …).challSimDF`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr SMTagDF Ty atomicFig8Ops atomicSessionOps atomicSig
  fig8CtT fig8CtV fig8SmCodecDF fig8SmIfaceDF lpubV partyToBool)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFKitTriple

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed guardRed_pos mapCtx mapTy mapEnvAux toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callAdaptR compilePureAuxComp
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8AdaptQDF fig8AdaptRDF
  fig8MsgT fig8SplitIn fig8SplitIn_eval fig8SrcQDFT fig8SrcRDFT smDFToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFDeliverDischarge (deliverEqCtBudget_le_pow30
  deliverFitIO_of_fits deliverLctEqBound deliverPtEqBound encode_len_le_of_fig8DFChalAnsA_tr
  srcOK_simDeliverCDF_bitLen)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (fits_mono')
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerChallenge (srcOK_simChallC'DFPaper)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerCorrupt (srcOK_simCorrCDFPaper)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerInjectDF (srcOK_simDeliverForgeCDF
  srcOK_simInjectCDF)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerStitch (armPostCh armPostCr armPostDf
  armPostDl armPostIj armPostTr armPreCh armPreCr armPreDf armPreDl armPreIj armPreTr envHd_eq_get0
  get_vsCh get_vsCr get_vsDf get_vsDl get_vsIj get_vsTr handleBaseCh handleBaseCr handleBaseDf
  handleBaseDl handleBaseIj handleBaseTr smDFQ smDFR srcOK_finishC'DFPaper srcOK_simHandleC'DFPaper
  srcOK_simInitCDF_sessDynKit vsCh vsCr vsDf vsDl vsIj vsTr)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerTransmit
  (srcOK_simTransmitC'DFPaper_qFuel)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)
open Computational.Proofs.WordRAM.Session.ChallSimDFOutP (outP_arm2_none
 outP_ch_of_tr_ans outP_cr_of_ans outP_df_of_ans outP_dl_clearMsg_of_ans outP_dl_of_ans
 outP_ij_of_ans outP_inl_none outP_tr_of_ans valFitsW_ct_of_tr_ans valFitsW_msg0_of_qenc_ch
 valFitsW_msg1_of_qenc_ch valFitsW_msg_of_qenc_tr)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (dfTightQPre smDFAuxT
  smDFSrcIface smDFSrcSig)
open Computational.Proofs.WordRAM.Session.ChallSimDFReachVal (dfTightQPre_ch_to_tr_strip_of_fit
  dfTightQPre_cr_exact dfTightQPre_df_of_fit dfTightQPre_dl_of_fit dfTightQPre_ij_of_fit
  dfTightQPre_tr_strip_of_fit dfTightStep_cr_le dfTightStep_dl_ij_df_le dfTightStep_tr_le
  valFitsW_toVal_mirrorEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK exprFitsW_liftReX liftReC_ret_of_qFree
  liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprWork_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.KitDFSimBridge (DFSimPkg.of_kitTriple)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fig8DFQueryFit
  sessQueryMaxF8 sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at df_gsuppFiniteAll_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dfSessQueryCode_tight dfTightChalWeight valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_challSimDF_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple envTake2 envTake3
  kitSOK_compilePureAuxRed_finish kitSOK_compilePureAuxRed_handle kitSOK_compilePureAuxRed_init)

/-! ## 1. Payload invariants, pure-struct adapter lemmas, and `idKeyLitExpr` bounds -/

private def smMsgOK (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (m : LibsignalMsgPublicPart × Plain ℓ) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (fig8MsgT ℓ Pt) (toDenSM ℓ Pt .msg m)

private def smCtOK (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] (c : Fig8C Pt) : Prop :=
  ValFitsW w (aEnc ℓ Pt) fig8CtT (toDenSM ℓ Pt .ct c) ∧ (BitCodec.encode c).length ≤ fig8DFAnsCap ℓ q n .tr

private def dfToSrcQ {ℓ : ℕ} {Pt : Type} : (Fig8DFG Pt ℓ).Domain → (smDFQ ℓ Pt).denote
  | .inl (.inl (.inl (.inl (.inl (p, m, r))))) => .inl (.inl (.inl (.inl (.inl (partyToBool p, m, r)))))
  | .inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))) => .inl (.inl (.inl (.inl (.inr (partyToBool p, m₀, m₁, r)))))
  | .inl (.inl (.inl (.inr (p, c)))) => .inl (.inl (.inl (.inr (partyToBool p, c))))
  | .inl (.inl (.inr (p, c))) => .inl (.inl (.inr (partyToBool p, c)))
  | .inl (.inr p) => .inl (.inr (partyToBool p))
  | .inr (p, c₁, c₂) => .inr (partyToBool p, c₁, c₂)

private inductive ExprPureStruct {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop where
  | var {Γ t} (v : ReductionDsl.Var Γ t) : ExprPureStruct (.var v)
  | unit {Γ} : ExprPureStruct (.unit : Expr O Γ .unit)
  | bool {Γ} (b : Bool) : ExprPureStruct (.bool b : Expr O Γ .bool)
  | none {Γ t} : ExprPureStruct (.none : Expr O Γ (.opt t))
  | nil {Γ t} : ExprPureStruct (.nil : Expr O Γ (.list t))
  | fst {Γ a b} {e : Expr O Γ (.prod a b)} : ExprPureStruct e → ExprPureStruct (.fst e)
  | snd {Γ a b} {e : Expr O Γ (.prod a b)} : ExprPureStruct e → ExprPureStruct (.snd e)
  | inl {Γ a b} {e : Expr O Γ a} : ExprPureStruct e → ExprPureStruct (.inl e : Expr O Γ (.sum a b))
  | inr {Γ a b} {e : Expr O Γ b} : ExprPureStruct e → ExprPureStruct (.inr e : Expr O Γ (.sum a b))
  | some {Γ t} {e : Expr O Γ t} : ExprPureStruct e → ExprPureStruct (.some e)
  | pair {Γ a b} {x : Expr O Γ a} {y : Expr O Γ b} : ExprPureStruct x → ExprPureStruct y → ExprPureStruct (.pair x y)
  | letE {Γ a b} {e : Expr O Γ a} {k : Expr O (a :: Γ) b} : ExprPureStruct e → ExprPureStruct k → ExprPureStruct (.letE e k)
  | caseSum {Γ a b t} {e : Expr O Γ (.sum a b)} {l : Expr O (a :: Γ) t} {r : Expr O (b :: Γ) t} :
      ExprPureStruct e → ExprPureStruct l → ExprPureStruct r → ExprPureStruct (.caseSum e l r)
  | caseOpt {Γ a t} {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t} :
      ExprPureStruct e → ExprPureStruct n → ExprPureStruct s → ExprPureStruct (.caseOpt e n s)

private theorem exprFitsW_of_pureStruct {w : ℕ} {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ t} (h : ExprPureStruct e) (ρ : Env Γ) : exprFitsW w enc e ρ := by
  induction h with
  | var _ | unit | bool _ | none | nil => exact trivial
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih => exact ih ρ
  | pair _ _ iha ihb => exact ⟨iha ρ, ihb ρ⟩
  | letE _ _ ihe ihk => exact ⟨ihe ρ, ihk (.cons _ ρ)⟩
  | @caseSum _ _ _ _ e _ _ _ _ _ ihe ihl ihr =>
      exact ⟨ihe ρ, by cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)⟩
  | @caseOpt _ _ _ e _ _ _ _ _ ihe ihn ihs =>
      exact ⟨ihe ρ, by cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)⟩

private theorem exprPureStruct_renameM {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h : ExprPureStruct e) (ξ : ⦃u : Ty S⦄ → ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) :
    ExprPureStruct (Expr.renameM ξ e) := by
  induction h generalizing Δ with
  | var _ => exact .var _ | unit => exact .unit | bool b => exact .bool b | none => exact .none | nil => exact .nil
  | fst _ ih => exact .fst (ih ξ) | snd _ ih => exact .snd (ih ξ)
  | inl _ ih => exact .inl (ih ξ) | inr _ ih => exact .inr (ih ξ) | some _ ih => exact .some (ih ξ)
  | pair _ _ iha ihb => exact .pair (iha ξ) (ihb ξ) | letE _ _ ihe ihk => exact .letE (ihe ξ) (ihk _)
  | caseSum _ _ _ ihe ihl ihr => exact .caseSum (ihe ξ) (ihl _) (ihr _)
  | caseOpt _ _ _ ihe ihn ihs => exact .caseOpt (ihe ξ) (ihn ξ) (ihs _)

private theorem vecU8_len32 (v : List.Vector (BitVec 8) 32) : (CryptoVerification.E2E.vecU8 v).length = 32 := by
  change (CryptoVerification.E2E.toU8 v.toList).length = 32; simp [CryptoVerification.E2E.toU8, v.toList_length]

private theorem mirrorRegime_of_slice {w q qep' : ℕ} (hw64 : 64 ≤ w)
    (hqep : qep' ≤ q + 5) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : MirrorRegime w q qep' fig8CapNat := by
  refine MirrorRegime.of_bounds hqep (by dsimp only [fig8CapNat]; omega) ?_
  show 2 * (q + 2) ^ 2 + 2 ^ 61 < 2 ^ w
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hsq : (q + 2) ^ 2 ≤ (2 ^ 31 - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hnum : 2 * (2 ^ 31 - 1) ^ 2 + 2 ^ 61 < 2 ^ 64 := by norm_num
  omega

private theorem deliverFitIO_of_slice {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (16 * w * ((fig8DFAnsCap ℓ q n .tr / 9 + 31) / 32 + ((sessQueryMaxF8 ℓ n + 1) / 9 + 31) / 32 + 5)) := by
  refine deliverFitIO_of_fits hWin.2 ?_
  have hslot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w :=
    sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h1 : 1024 * 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hWin.1)
  have h2 : sessQueryMaxF8 ℓ n ≤ sessQueryMaxSlot ℓ n := by dsimp only [sessQueryMaxSlot, sessQueryMaxF8]; omega
  change 11 * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) + (sessQueryMaxF8 ℓ n + 1)) + 21504 < 2 ^ w; omega

private def challSimDFReach (ℓ w n q qep' qFuel : ℕ) (Pt : Type) [BitCodec Pt] (idOf : Party → IdentityKey) (k : ℕ)
    (s : (Ty.prod (mapTy (fSortSM ℓ Pt) (CryptoGames.SM.mirrorTy : Ty (smDFSrcSig ℓ Pt))) (smDFAuxT ℓ Pt)).denote) : Prop :=
  s.2 = (idOf .A, idOf .B) ∧ ∃ st,
    s.1 = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (CryptoGames.SM.mirrorTy : Ty (smDFSrcSig ℓ Pt)) (CryptoGames.SM.mirrorEnc st) ∧
    MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel k st

section Core

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFBase" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "ReI" hw0:max => reSampI DFBase (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
local notation "LKitE" hw0:max e:max => kitLiftE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e
local notation "LKitC" hw0:max c:max => kitLiftC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c
local notation "ToVal" => toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "MirT" => (CryptoGames.SM.mirrorTy : Ty (smDFSrcSig ℓ Pt))
local notation "MBun" => smDFPureAuxBundle ℓ Pt C Dh encPt encT lam
local notation "AdF" idOf:max => smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptQDF_eval_qenc (t : (Fig8DFG Pt ℓ).Domain) :
    (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil) = ToVal (smDFQ ℓ Pt) (dfToSrcQ t) := by
  rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub₀, m₀⟩, ⟨pub₁, m₁⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) | ⟨p, c₁, c₂⟩)
  · cases r <;> rfl
  · cases r <;> rfl
  all_goals rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_tr (q0) (r : Option (Fig8C Pt)) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) (.inl (.inl (.inl (.inl (.inl r)))))) (.cons (.inl q0) .nil)) =
      .inl (r.map (toDenSM ℓ Pt .ct)) := by cases r <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_ch (q1) (r : Option (Fig8C Pt)) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) (.inl (.inl (.inl (.inl (.inr r)))))) (.cons (.inr (.inl q1)) .nil)) =
      .inl (r.map (toDenSM ℓ Pt .ct)) := by cases r <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_dl (q2) (r : ((smDFSrcIface ℓ Pt).cod .dl).denote) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) (.inl (.inl (.inl (.inr r))))) (.cons (.inr (.inr (.inl q2))) .nil)) =
      .inr (.inl (ToVal ((smDFSrcIface ℓ Pt).cod .dl) r)) := by rcases r with _ | (⟨⟩ | ⟨a, b, _ | m⟩) <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_ij (q3) (r : ((smDFSrcIface ℓ Pt).cod .ij).denote) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) (.inl (.inl (.inr r)))) (.cons (.inr (.inr (.inr (.inl q3)))) .nil)) =
      .inr (.inl (ToVal ((smDFSrcIface ℓ Pt).cod .ij) r)) := by rcases r with _ | (⟨⟩ | ⟨a, b, _ | m⟩) <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_cr (q4) (r : ((smDFSrcIface ℓ Pt).cod .cr).denote) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) (.inl (.inr r))) (.cons (.inr (.inr (.inr (.inr (.inl q4))))) .nil)) =
      .inr (.inr (ToVal ((smDFSrcIface ℓ Pt).cod .cr) r)) := by cases r <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_eval_df (q5) (r : ((smDFSrcIface ℓ Pt).cod .df).denote) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) (.inr r)) (.cons (.inr (.inr (.inr (.inr (.inr q5))))) .nil)) =
      .inr (.inl (ToVal ((smDFSrcIface ℓ Pt).cod .df) r)) := by rcases r with _ | (⟨⟩ | ⟨a, b, _ | m⟩) <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem exprWork_liftReX_of_pureStruct (opX : (o : (SOps).Op) → ((SOps).dom o).denote → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {e : Expr FOps Γ t} (h : ExprPureStruct e) (ρ : Env Γ) :
    exprWork opX (liftReX C K Dh encPt encT decT lam e) ρ = 0 := by
  induction h with
  | var _ | unit | bool _ | none | nil => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih => exact ih ρ
  | pair _ _ iha ihb => change exprWork opX _ ρ + exprWork opX _ ρ = 0; rw [iha ρ, ihb ρ]
  | @letE _ _ _ e _ _ _ ihe ihk => change exprWork opX _ ρ + exprWork opX _ (.cons _ ρ) = 0; rw [liftReX_eval, ihe ρ, ihk (.cons (e.eval ρ) ρ)]
  | @caseSum _ _ _ _ e _ _ _ _ _ ihe ihl ihr =>
      change exprWork opX (liftReX C K Dh encPt encT decT lam e) ρ + _ = 0
      rw [ihe ρ, Nat.zero_add, liftReX_eval]; cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | @caseOpt _ _ _ e _ _ _ _ _ ihe ihn ihs =>
      change exprWork opX (liftReX C K Dh encPt encT decT lam e) ρ + _ = 0
      rw [ihe ρ, Nat.zero_add, liftReX_eval]; cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem liftQFree_of_pureStruct {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr FOps Γ t} (h : ExprPureStruct e) :
    Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam e := by
  induction h with
  | var _ | unit | bool _ | none | nil => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih => exact ih
  | pair _ _ iha ihb | letE _ _ iha ihb => change _ && _ = true; rw [Bool.and_eq_true]; exact ⟨iha, ihb⟩
  | caseSum _ _ _ ihe ihl ihr | caseOpt _ _ _ ihe ihl ihr =>
      change (_ && _) && _ = true; rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨ihe, ihl⟩, ihr⟩

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptQDF_pureStruct : ExprPureStruct (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptQDF]; repeat' (first | exact .var _ | apply ExprPureStruct.caseSum | apply ExprPureStruct.inl | apply ExprPureStruct.inr)

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] K decT in
private theorem fig8AdaptRDF_pureStruct : ExprPureStruct (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptRDF]
  repeat' (first | exact .var _ | exact .none | apply ExprPureStruct.caseSum | apply ExprPureStruct.letE | apply ExprPureStruct.inl | apply ExprPureStruct.inr)

omit [Inhabited Pt] [SampleableType Pt] K decT in
private theorem idKeyLit_exprFitsW (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (ik : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam ik) ρ := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw64
  have hlen := vecU8_len32 ik.publicKey.bytes
  have hio1 : (ReductionDsl.atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)) () = 3 := by
    change 1 + ((CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length + 31) / 32 + 1 = 3; rw [hlen]
  have hio2 : (ReductionDsl.atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (CryptoVerification.E2E.vecU8 ik.publicKey.bytes) = 4 := by
    change ((CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length + 31) / 32 + 1 + 2 = 4; rw [hlen]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩
  · change (aEnc ℓ Pt (.pbytes 32) (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)).length < 2 ^ w
    rw [Computational.Proofs.WordRAM.Native.PqLay.pb_encode_length, hlen]
    have : 9 * 32 + 1 < 2 ^ 64 := by norm_num
    omega
  · change Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((ReductionDsl.atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)) () + 1) < 2 ^ w
    dsimp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]; rw [hio1]
    have : 16 * 192 * (3 + 1) < 2 ^ 64 := by norm_num
    have := Nat.mul_le_mul_right (3 + 1) (Nat.mul_le_mul_left 16 hw192); omega
  · change (BitCodec.encode (⟨CryptoVerification.E2E.u8Vec 32 (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)⟩ : PublicKey)).length < 2 ^ w
    rw [Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length]
    have : 256 < 2 ^ 64 := by norm_num
    omega
  · change Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((ReductionDsl.atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (CryptoVerification.E2E.vecU8 ik.publicKey.bytes) + 1) < 2 ^ w
    dsimp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]; rw [hio2]
    have : 16 * 192 * (4 + 1) < 2 ^ 64 := by norm_num
    have := Nat.mul_le_mul_right (4 + 1) (Nat.mul_le_mul_left 16 hw192); omega

omit [Inhabited Pt] in
private theorem idKeyLit_exprWork_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {hw0 : 0 < w}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (ReI hw0)} (hfin : GsuppFiniteAll _ A)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode DFBase) (ik : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprWork (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
      (liftReX C K Dh encPt encT decT lam (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam ik)) ρ ≤ 150000 := by
  have hlen := vecU8_len32 ik.publicKey.bytes
  change (0 + (1377 * (32 + (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length) +
      1377 * (1 + ((CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length + 31) / 32 + 1))) +
    (1377 * 33 + 1377 * (((CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length + 31) / 32 + 1 + 2)) ≤ 150000
  rw [hlen]; norm_num

omit [Inhabited Pt] in
private theorem sessOK_kitLiftE_qFree {hw0 : 0 < w}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (ReI hw0)}
    {Wd : Computational.Proofs.WordRAM.Compile.DynSites.SiteD SOps (ReI hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {e : Expr FOps Γ t} (hq : Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq' : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork Wd.f (liftReX C K Dh encPt encT decT lam e) ρ ≤ B) :
    SessOK w (aEnc ℓ Pt) A Wd P (LKitE hw0 e) Q B := by
  change SessOK w (aEnc ℓ Pt) A Wd P (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.ret e)) Q B
  rw [liftReC_ret_of_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (hw0 := hw0) e hq]
  exact SessOK.ret A Wd
    (fun ρ hp hρ => (exprFitsW_liftReX (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (aEnc ℓ Pt) e ρ).mpr (hfits ρ hp hρ))
    (fun ρ hp hρ => by rw [liftReX_eval]; exact hq' ρ hp hρ) hdyn

/-! ## 2. All-6-handler `SrcOK` step (`srcOK_simHandleC'DFPaper_all6`) -/

private theorem srcOK_simHandleC'DFPaper_all6 {n q qep' qFuel k xDS : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (hfin : GsuppFiniteAll (ReI (by omega : 0 < w)) (dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat))
    (hPtLe : ptBitsOf Pt ≤ 512) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    (hqF : qFuel ≤ q + 2) (hReg : MirrorRegime w q qep' fig8CapNat)
    (hFitIO : Fits w (16 * w * ((fig8DFAnsCap ℓ q n .tr / 9 + 31) / 32 + ((sessQueryMaxF8 ℓ n + 1) / 9 + 31) / 32 + 5)))
    (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS)
    (t : (Fig8DFG Pt ℓ).Domain) (htFit : fig8DFQueryFit ℓ n t)
    (htVal : ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t)) :
    let hw0 : 0 < w := by omega
    let A := dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let R : (smDFAuxT ℓ Pt).denote → Env [MirT, smDFQ ℓ Pt] → Prop := fun aux ρs =>
      aux = (idOf .A, idOf .B) ∧ (∃ st, ρs.get .zero = CryptoGames.SM.mirrorEnc st ∧
        MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧ ρs.get (.succ .zero) = dfToSrcQ t
    let S : (smDFAuxT ℓ Pt).denote → Env [MirT, smDFQ ℓ Pt] → (Ty.prod (smDFR ℓ Pt) MirT : Ty (smDFSrcSig ℓ Pt)).denote → Prop := fun _ _ v =>
      (∃ st', v.2 = CryptoGames.SM.mirrorEnc st' ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel k st') ∧
      (let rOut := (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons (ToVal (smDFR ℓ Pt) v.1) (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
       Fig8DFRMatch t rOut ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q rOut)
    SrcOK K decT hw0 (aEnc ℓ Pt) A (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W MBun
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (CryptoGames.SM.simHandleC'DFPaper qFuel 3 qep')
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) xDS := by
  intro hw0 A qc R S
  have hCt_tr : ∀ (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote) (c : Fig8C Pt),
      A (.inr (.inr SMTagDF.tr)) x (some (toDenSM ℓ Pt .ct c)) → smCtOK ℓ w n q Pt c := fun x c hA =>
    ⟨valFitsW_ct_of_tr_ans x (toDenSM ℓ Pt .ct c) hA, encode_len_le_of_fig8DFChalAnsA_tr hA⟩
  have hpow36 : 2 ^ 36 * (q + 2) ≤ 2 ^ 42 * (q + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hB_tr : 97 * (sessSendMaxF8 ℓ + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .tr ≤ xDS := by
    have := dfTightStep_tr_le (ℓ := ℓ) (n := n) (q := q) hw192; omega
  have hB_eq : deliverPtEqBound (ptBitsOf Pt) (outerPrimCap ℓ) w + deliverLctEqBound (fig8DFAnsCap ℓ q n .tr) w ≤ 2 ^ 30 :=
    deliverEqCtBudget_le_pow30 hw64 hw192 hPtLe hℓ le_rfl le_rfl
  have hB_dl : 97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .dl +
      qFuel * (deliverPtEqBound (ptBitsOf Pt) (outerPrimCap ℓ) w + deliverLctEqBound (fig8DFAnsCap ℓ q n .tr) w) ≤ xDS := by
    have := dfTightStep_dl_ij_df_le (ℓ := ℓ) (n := n) (q := q) hw192 .dl (Or.inl rfl)
    have := Nat.mul_le_mul hqF hB_eq; have : 2 ^ 36 + 2 ^ 30 ≤ 2 ^ 42 := by norm_num
    have : 2 ^ 36 * (q + 2) + (q + 2) * 2 ^ 30 ≤ 2 ^ 42 * (q + 2) := by nlinarith
    omega
  have hB_ij : 97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .ij ≤ xDS := by
    have := dfTightStep_dl_ij_df_le (ℓ := ℓ) (n := n) (q := q) hw192 .ij (Or.inr (Or.inl rfl)); omega
  have hB_cr : 97 * 4 + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .cr ≤ xDS := by
    have := dfTightStep_cr_le (ℓ := ℓ) (n := n) (q := q) hw192; omega
  have hB_df : 97 * (sessQueryMaxF8 ℓ n + 1) + dfTightChalWeight w (fig8DFAnsCap ℓ q n) .df ≤ xDS := by
    have := dfTightStep_dl_ij_df_le (ℓ := ℓ) (n := n) (q := q) hw192 .df (Or.inr (Or.inr rfl)); omega
  refine srcOK_simHandleC'DFPaper idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) qFuel 3 qep' xDS _ _ _ _ _ _
    hB_tr hB_tr hB_dl hB_ij hB_cr hB_df R S (fun _ _ h => h.1) ?_ ?_ ?_ ?_ ?_ ?_
  · refine (srcOK_simTransmitC'DFPaper_qFuel idOf hw64 hw192 hw0 RAMMacros.none hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n)
      (cap := fig8DFAnsCap ℓ q n .tr) fig8CapNat (fun _ _ h => h) (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) hCt_tr (n := k)
      (Lq := sessSendMaxF8 ℓ + 1) hqF hReg (vsTr ℓ Pt) .zero).conseq
      (fun ρ ⟨aux, ρs, hρ, ⟨haux, ⟨st, hst, hreach⟩, htEq⟩, hq⟩ => by
        rw [htEq] at hq; rcases t with (((((⟨p, m, r⟩ | _) | _) | _) | _) | _) <;> try cases hq
        have harg : ρs.get .zero = (partyToBool p, m, r) := by
          rw [← envHd_eq_get0 ρs]; injection hq with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4; injection h4 with h5; exact h5.symm
        exact ⟨aux, ρs, hρ, haux, ⟨st, by rw [get_vsTr]; exact hst, hreach⟩,
          harg ▸ valFitsW_msg_of_qenc_tr p m r htVal, harg ▸ dfTightQPre_tr_strip_of_fit aux p m r htFit⟩)
      (fun ρ y ⟨aux, ρs, hρ, hR, hq⟩ ⟨_, _, v, _, _, hvEq, hv⟩ => by
        refine ⟨aux, ρs, v, hρ, ⟨hR, hq⟩, hvEq, ?_⟩; rw [hR.2.2] at hq
        rcases t with (((((⟨p, m, r⟩ | _) | _) | _) | _) | _) <;> try cases hq
        exact ⟨hv.1, by rw [fig8AdaptRDF_eval_tr _ v.1]; exact outP_tr_of_ans p m r _ _ hv.2.1⟩) le_rfl
  · refine srcOK_simChallC'DFPaper hw64 hw192 RAMMacros.none hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n)
      (cap := fig8DFAnsCap ℓ q n .tr) fig8CapNat (fun _ _ h => h) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) hReg hqF
      (fun x y ct hy hA => hCt_tr x ct (by rw [hy] at hA; exact hA)) (vsCh ℓ Pt) .zero (armPreCh R) (armPostCh S)
      (fun aux ρs ⟨⟨haux, ⟨st, hst, hreach⟩, htEq⟩, hq⟩ => by
        rw [htEq] at hq; rcases t with (((((_ | ⟨p, m₀, m₁, r⟩) | _) | _) | _) | _) <;> try cases hq
        have harg : ρs.get .zero = (partyToBool p, m₀, m₁, r) := by
          rw [← envHd_eq_get0 ρs]; injection hq with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4; injection h4 with h5; exact h5.symm
        exact ⟨haux, st, by rw [get_vsCh]; exact hst, hreach,
          by rw [harg]; cases st.b <;> [exact valFitsW_msg0_of_qenc_ch p m₀ m₁ r htVal; exact valFitsW_msg1_of_qenc_ch p m₀ m₁ r htVal],
          harg ▸ dfTightQPre_ch_to_tr_strip_of_fit aux st.b p m₀ m₁ r htFit⟩)
      (fun aux ρs v st' ⟨hR, hq⟩ hv hreach hbody => by
        rw [hR.2.2] at hq; rcases t with (((((_ | ⟨p, m₀, m₁, r⟩) | _) | _) | _) | _) <;> try cases hq
        refine ⟨⟨st', hv, hreach⟩, ?_⟩; rw [fig8AdaptRDF_eval_ch _ v.1]
        rcases hbody with hnone | ⟨_, x, y, _, _, hy, hA⟩
        · rw [hnone]; exact outP_inl_none _
        · have hy' : v.1.map (toDenSM ℓ Pt .ct) = y := by cases hv1 : v.1 <;> [rw [hv1] at hy; rw [hv1] at hy] <;> exact hy.symm
          rw [hy']; exact outP_ch_of_tr_ans p m₀ m₁ r x y hA)
  · refine (srcOK_simDeliverCDF_bitLen idOf hw64 hw192 hw0 RAMMacros.none hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n)
      (cap := fig8DFAnsCap ℓ q n .dl) fig8CapNat (fig8DFAnsCap ℓ q n .tr) (fun _ _ h => h) hPt
      (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) (fun _ hc => hc.2) (n := k) (Lq := sessQueryMaxF8 ℓ n + 1)
      hqF hReg hFitIO (vsDl ℓ Pt) .zero).conseq
      (fun ρ ⟨aux, ρs, hρ, ⟨haux, ⟨st, hst, hreach⟩, htEq⟩, hq⟩ => by
        rw [htEq] at hq; rcases t with (((((_ | _) | ⟨p, c⟩) | _) | _) | _) <;> try cases hq
        have harg : ρs.get .zero = (partyToBool p, c) := by
          rw [← envHd_eq_get0 ρs]; injection hq with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4; exact h4.symm
        exact ⟨aux, ρs, hρ, haux, ⟨st, by rw [get_vsDl]; exact hst, hreach⟩, harg ▸ dfTightQPre_dl_of_fit aux p c htFit⟩)
      (fun ρ y ⟨aux, ρs, hρ, hR, hq⟩ ⟨_, _, v, _, _, hvEq, hreach', rr₀, hA, _, hcase⟩ => by
        refine ⟨aux, ρs, v, hρ, ⟨hR, hq⟩, hvEq, hreach', ?_⟩; rw [hR.2.2] at hq
        rcases t with (((((_ | _) | ⟨p, c⟩) | _) | _) | _) <;> try cases hq
        rw [fig8AdaptRDF_eval_dl _ v.1]
        rcases hcase with rfl | ⟨t', i', m, hrr₀, hv₁⟩
        · exact outP_dl_of_ans p c _ _ hA
        · rw [hv₁]; rw [hrr₀] at hA; exact outP_dl_clearMsg_of_ans p c _ t' i' (m.map (toDenSM ℓ Pt .msg)) hA) le_rfl
  · refine srcOK_simInjectCDF hw64 hw192 RAMMacros.none hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n)
      (cap := fig8DFAnsCap ℓ q n .ij) fig8CapNat (fun _ _ h => h) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim)
      hReg hqF (vsIj ℓ Pt) .zero (armPreIj R) (armPostIj S)
      (fun aux ρs ⟨⟨haux, ⟨st, hst, hreach⟩, htEq⟩, hq⟩ => by
        rw [htEq] at hq; rcases t with (((((_ | _) | _) | ⟨p, c⟩) | _) | _) <;> try cases hq
        have harg : ρs.get .zero = (partyToBool p, c) := by
          rw [← envHd_eq_get0 ρs]; injection hq with h1; injection h1 with h2; injection h2 with h3; exact h3.symm
        exact ⟨haux, ⟨st, by rw [get_vsIj]; exact hst, hreach⟩, harg ▸ dfTightQPre_ij_of_fit aux p c htFit⟩)
      (fun aux ρs v st' ⟨hR, hq⟩ hv hreach x y _ hy hA => by
        rw [hR.2.2] at hq; rcases t with (((((_ | _) | _) | ⟨p, c⟩) | _) | _) <;> try cases hq
        exact ⟨⟨st', hv, hreach⟩, by rw [fig8AdaptRDF_eval_ij _ v.1, ← hy]; exact outP_ij_of_ans p c x y hA⟩)
  · refine srcOK_simCorrCDFPaper hw64 hw192 RAMMacros.none hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n)
      (cap := fig8DFAnsCap ℓ q n .cr) fig8CapNat (fun _ _ h => h) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim)
      hReg hqF (vsCr ℓ Pt) .zero (armPreCr R) (armPostCr S)
      (fun aux ρs ⟨⟨haux, ⟨st, hst, hreach⟩, htEq⟩, hq⟩ => by
        rw [htEq] at hq; rcases t with (((((_ | _) | _) | _) | p) | _) <;> try cases hq
        exact ⟨haux, ⟨st, by rw [get_vsCr]; exact hst, hreach⟩, dfTightQPre_cr_exact aux (ρs.get .zero)⟩)
      (fun aux ρs v st' ⟨hR, hq⟩ hv hreach hbody => by
        rw [hR.2.2] at hq; rcases t with (((((_ | _) | _) | _) | p) | _) <;> try cases hq
        refine ⟨⟨st', hv, hreach⟩, ?_⟩; rw [fig8AdaptRDF_eval_cr _ v.1]
        rcases hbody with hnone | ⟨x, y, _, hy, hA⟩
        · rw [hnone]; exact outP_arm2_none _
        · rw [← hy]; exact outP_cr_of_ans p x y hA)
  · refine srcOK_simDeliverForgeCDF hw64 hw192 RAMMacros.none hfin (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n)
      (cap := fig8DFAnsCap ℓ q n .df) fig8CapNat (fun _ _ h => h) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim)
      hReg hqF (vsDf ℓ Pt) .zero (armPreDf R) (armPostDf S)
      (fun aux ρs ⟨⟨haux, ⟨st, hst, hreach⟩, htEq⟩, hq⟩ => by
        rw [htEq] at hq; rcases t with (((((_ | _) | _) | _) | _) | ⟨p, c₁, c₂⟩) <;> try cases hq
        have harg : ρs.get .zero = (partyToBool p, (c₁, c₂)) := by
          rw [← envHd_eq_get0 ρs]; injection hq with h1; exact h1.symm
        exact ⟨haux, ⟨st, by rw [get_vsDf]; exact hst, hreach⟩, harg ▸ dfTightQPre_df_of_fit aux p c₁ c₂ htFit⟩)
      (fun aux ρs v st' ⟨hR, hq⟩ hv hreach x y _ hy hA => by
        rw [hR.2.2] at hq; rcases t with (((((_ | _) | _) | _) | _) | ⟨p, c₁, c₂⟩) <;> try cases hq
        exact ⟨⟨st', hv, hreach⟩, by rw [fig8AdaptRDF_eval_df _ v.1, ← hy]; exact outP_df_of_ans p c₁ c₂ x y hA⟩)

/-! ## 3. Complete `KitSessTriple` on `compilePureAuxRed` (`init` / `handle` / `finish`) -/

private theorem kitSessTriple_challSimDF_core {n q qep' qFuel xDS : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (hfin : GsuppFiniteAll (ReI (by omega : 0 < w)) (dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat))
    (hPtLe : ptBitsOf Pt ≤ 512) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    (hqF : qFuel ≤ q + 2) (hReg : MirrorRegime w q qep' fig8CapNat)
    (hFitIO : Fits w (16 * w * ((fig8DFAnsCap ℓ q n .tr / 9 + 31) / 32 + ((sessQueryMaxF8 ℓ n + 1) / 9 + 31) / 32 + 5)))
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) (hQinFit : ∀ t, Q_in t → fig8DFQueryFit ℓ n t)
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS) :
    let hw0 : 0 < w := by omega
    let qc := dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let R₀ := compilePureAuxRed MBun (AdF idOf) (CryptoGames.SM.challSimDF'PaperProg qFuel 3 qep')
    KitSessTriple hw64 hw192 hfin qc R₀ (challSimDFReach ℓ w n q qep' qFuel Pt idOf) Q_in
      (fun t r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) qFuel 300006 xDS 0 := by
  intro hw0 qc R₀
  let A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (ReI hw0) :=
    dfChalAnsA_at (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
  let R : CostedReduction (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
      (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool := CryptoGames.SM.challSimDF'PaperProg qFuel 3 qep'
  let Reach := challSimDFReach ℓ w n q qep' qFuel Pt idOf
  let σ₀ : Ty (atomicSig ℓ Pt) := Ty.prod (mapTy (fSortSM ℓ Pt) MirT) (smDFAuxT ℓ Pt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k s _ ⟨_, st, hs1, hreach⟩
    have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw64
    have h256 : 256 < 2 ^ w := by
      have : 256 < 2 ^ 64 := by norm_num
      omega
    have hId : ∀ ik : IdentityKey, ValFitsW w (aEnc ℓ Pt) ReductionDsl.IdKey ik := fun ik => by
      change (BitCodec.encode ik.publicKey).length < 2 ^ w
      rw [Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length]; exact h256
    exact ⟨hs1 ▸ valFitsW_toVal_mirrorEnc hReg hqF (fun _ hm => hm) (fun _ hc => hc.1) hreach, hId s.2.1, hId s.2.2⟩
  · -- init
    have hSplitWork : ∀ (ik : IdentityKey) (ρ : Env [.unit]),
        exprWork Wd.f (liftReX C K Dh encPt encT decT lam
          (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam ik)) ρ ≤ 150000 :=
      fun ik ρ => idKeyLit_exprWork_le hw64 hw192 hfin qc ik ρ
    have hcore := (srcOK_simInitCDF_sessDynKit (MsgOK := smMsgOK ℓ w Pt) (CtOK := smCtOK ℓ w n q Pt) hw64 hw192 RAMMacros.none hfin qc
      idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) fig8CapNat qep' qFuel (fun aux _ => aux = (idOf .A, idOf .B)) (fun _ _ h => h)).sessOK
    suffices ∀ (opM sampM qM) (cInit cHandle cFinish)
        (A' : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (ReI hw0))
        (Wd' : Computational.Proofs.WordRAM.Compile.DynSites.SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReI hw0)),
        let M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle
          (smDFSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps (smDFSrcIface ℓ Pt)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (smDFAuxT ℓ Pt) :=
          ⟨fSortSM ℓ Pt, opM, sampM, qM⟩
        let R' : CostedReduction (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
          (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
          .unit .unit .bool .bool := ⟨MirT, cInit, cHandle, cFinish⟩
        (∀ (ik : IdentityKey) (ρ : Env [.unit]),
          exprWork Wd'.f (liftReX C K Dh encPt encT decT lam
            (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam ik)) ρ ≤ 150000) →
        SessOK w (aEnc ℓ Pt) A' Wd'
          (SrcInv (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun (aux : (smDFAuxT ℓ Pt).denote) (_ : Env [.unit]) => aux = (idOf .A, idOf .B)))
          (LKitC hw0 (compilePureAuxComp M cInit))
          (SrcPost (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
            (fun (aux : (smDFAuxT ℓ Pt).denote) (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
            (fun _ _ (v : (Ty.prod .unit MirT : Ty (smDFSrcSig ℓ Pt)).denote) =>
              ∃ st, v.2 = CryptoGames.SM.mirrorEnc st ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel qFuel st)) 6 →
        SessOK w (aEnc ℓ Pt) A' Wd' (fun _ => True) (LKitC hw0 (compilePureAuxRed M (AdF idOf) R').init) (fun _ y => Reach qFuel y.2) 300006 by
      exact this (MBun).opMacro (MBun).sampMacro (MBun).queryMacro R.init R.handle R.finish A Wd hSplitWork hcore
    intro opM sampM qM cInit cHandle cFinish A' Wd' M R' hSW hcore'
    let P₁ : Env [Ty.prod (mapTy M.fSort .unit) (smDFAuxT ℓ Pt), .unit] → Prop := fun ρ => envHd ρ = ((), (idOf .A, idOf .B))
    let P₂ : Env [smDFAuxT ℓ Pt, Ty.prod (mapTy M.fSort .unit) (smDFAuxT ℓ Pt), .unit] → Prop :=
      fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = ((), (idOf .A, idOf .B))
    let P₃ : Env [mapTy M.fSort .unit, smDFAuxT ℓ Pt, Ty.prod (mapTy M.fSort .unit) (smDFAuxT ℓ Pt), .unit] → Prop :=
      fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)
    have h₁ : SessOK w (aEnc ℓ Pt) A' Wd' (fun _ => True) (LKitE hw0 (AdF idOf).splitIn) (fun ρ y => P₁ (.cons y ρ)) 300000 := by
      refine sessOK_kitLiftE_qFree rfl ?_ ?_ ?_
      · exact fun ρ _ _ => ⟨trivial, idKeyLit_exprFitsW hw64 hw192 (idOf .A) ρ, idKeyLit_exprFitsW hw64 hw192 (idOf .B) ρ⟩
      · exact fun ρ _ _ => by rcases ρ with _ | ⟨⟨⟩, _ | _⟩; exact fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam
      · exact fun ρ _ _ => by
          have hA := hSW (idOf .A) ρ; have hB := hSW (idOf .B) ρ
          dsimp only [liftReX] at hA hB
          change 0 + (_ + _) ≤ 300000; omega
    have h₂ : SessOK w (aEnc ℓ Pt) A' Wd' P₁ (LKitE hw0 (.snd (.var .zero))) (fun ρ y => P₂ (.cons y ρ)) 0 := by
      refine sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) ?_ (fun _ _ _ => le_rfl)
      exact fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; change x = _ at h; change x.2 = _ ∧ x = _; rw [h]; exact ⟨rfl, rfl⟩
    have h₃ : SessOK w (aEnc ℓ Pt) A' Wd' P₂ (LKitE hw0 (.fst (.var (.succ .zero)))) (fun ρ y => P₃ (.cons y ρ)) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) (fun _ h _ => h.1) (fun _ _ _ => le_rfl)
    have hPc : ∀ ρ, P₃ ρ → SrcInv (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B)) (envTake2 ρ) :=
      fun ρ haux => ⟨(idOf .A, idOf .B), .cons () .nil, by rcases ρ with _ | ⟨⟨⟩, _ | ⟨aux, _⟩⟩; dsimp only [envTake2, P₃, envHd, envTl] at haux ⊢; rw [haux]; rfl, rfl⟩
    have h₄ : SessOK w (aEnc ℓ Pt) A' Wd'
        (fun ρ => P₃ (envTl ρ) ∧ SrcPost (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
          (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
          (fun _ _ (v : (Ty.prod .unit MirT : Ty (smDFSrcSig ℓ Pt)).denote) =>
            ∃ st, v.2 = CryptoGames.SM.mirrorEnc st ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel qFuel st)
          (envTake2 (envTl ρ)) (envHd ρ))
        (LKitE hw0 (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 (AdF idOf).adaptAIn)) (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
        (fun _ y => Reach qFuel y.2) 0 := by
      refine sessOK_kitLiftE_qFree rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, trivial⟩) ?_ (fun _ _ _ => le_rfl)
      exact fun ρ ⟨hP₃, _, _, v, _, _, hv, st, hstEq, hreach⟩ _ => by
        rcases ρ with _ | ⟨v', _ | ⟨_, _ | ⟨aux', _⟩⟩⟩
        change aux' = _ at hP₃; change v' = ToVal (Ty.prod .unit MirT) v at hv
        exact ⟨hP₃, st, by change v'.2 = _; rw [hv]; change ToVal MirT v.2 = _; rw [hstEq], hreach⟩
    exact (kitSOK_compilePureAuxRed_init M (AdF idOf) R' h₁ h₂ h₃ hcore' hPc h₄).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl
  · -- handle
    intro k _ t ht
    have hcore := (srcOK_simHandleC'DFPaper_all6 (k := k) hw64 hw192 hℓ idOf hfin hPtLe hPt hqF hReg hFitIO hxDS t (hQinFit t ht) (hQinVal t ht)).sessOK
    suffices ∀ (opM sampM qM) (cInit cHandle cFinish)
        (A' : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (ReI hw0))
        (Wd' : Computational.Proofs.WordRAM.Compile.DynSites.SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReI hw0)),
        let M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle
          (smDFSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps (smDFSrcIface ℓ Pt)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (smDFAuxT ℓ Pt) :=
          ⟨fSortSM ℓ Pt, opM, sampM, qM⟩
        let R' : CostedReduction (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
          (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
          .unit .unit .bool .bool := ⟨MirT, cInit, cHandle, cFinish⟩
        SessOK w (aEnc ℓ Pt) A' Wd'
          (SrcInv (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
            (fun (aux : (smDFAuxT ℓ Pt).denote) (ρs : Env [MirT, smDFQ ℓ Pt]) => aux = (idOf .A, idOf .B) ∧
              (∃ st, ρs.get .zero = CryptoGames.SM.mirrorEnc st ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧
              ρs.get (.succ .zero) = dfToSrcQ t))
          (LKitC hw0 (compilePureAuxComp M cHandle))
          (SrcPost (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
            (fun (aux : (smDFAuxT ℓ Pt).denote) (ρs : Env [MirT, smDFQ ℓ Pt]) => aux = (idOf .A, idOf .B) ∧
              (∃ st, ρs.get .zero = CryptoGames.SM.mirrorEnc st ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧
              ρs.get (.succ .zero) = dfToSrcQ t)
            (fun _ _ (v : (Ty.prod (smDFR ℓ Pt) MirT : Ty (smDFSrcSig ℓ Pt)).denote) =>
              (∃ st', v.2 = CryptoGames.SM.mirrorEnc st' ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel k st') ∧
              (let r := (AdF idOf).adaptR.eval (.cons (ToVal (smDFR ℓ Pt) v.1) (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)); Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r))) xDS →
        SessOK w (aEnc ℓ Pt) A' Wd'
          (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
          (LKitC hw0 (compilePureAuxRed M (AdF idOf) R').handle)
          (fun _ v => Reach k v.2 ∧ Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) xDS by
      exact this (MBun).opMacro (MBun).sampMacro (MBun).queryMacro R.init R.handle R.finish A Wd hcore
    intro opM sampM qM cInit cHandle cFinish A' Wd' M R' hcore'
    let Pin : Env [σ₀, (fig8SmCodecDF ℓ Pt).Q] → Prop := fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t
    let P₁ : Env [smDFAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q] → Prop :=
      fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Reach (k + 1) (envHd (envTl ρ)) ∧ envHd (envTl (envTl ρ)) = (fig8SmCodecDF ℓ Pt).qenc t
    let P₂ : Env [mapTy M.fSort (smDFQ ℓ Pt), smDFAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q] → Prop :=
      fun ρ => envHd ρ = ToVal (smDFQ ℓ Pt) (dfToSrcQ t) ∧ envHd (envTl ρ) = (idOf .A, idOf .B) ∧
        Reach (k + 1) (envHd (envTl (envTl ρ))) ∧ envHd (envTl (envTl (envTl ρ))) = (fig8SmCodecDF ℓ Pt).qenc t
    let P₃ : Env [mapTy M.fSort MirT, mapTy M.fSort (smDFQ ℓ Pt), smDFAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q] → Prop :=
      fun ρ => (∃ st, envHd ρ = ToVal MirT (CryptoGames.SM.mirrorEnc st) ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧
        envHd (envTl ρ) = ToVal (smDFQ ℓ Pt) (dfToSrcQ t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧
        envHd (envTl (envTl (envTl (envTl ρ)))) = (fig8SmCodecDF ℓ Pt).qenc t
    have h₁ : SessOK w (aEnc ℓ Pt) A' Wd' Pin (LKitE hw0 (.snd (.var .zero))) (fun ρ y => P₁ (.cons y ρ)) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) (fun ρ ⟨hR, hq⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hR.1, hR, hq⟩) (fun _ _ _ => le_rfl)
    have hQStr : ExprPureStruct (O := FOps) (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (AdF idOf).adaptQ) :
        Expr FOps [smDFAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q] (mapTy M.fSort (smDFQ ℓ Pt))) :=
      .letE (.var _) (exprPureStruct_renameM fig8AdaptQDF_pureStruct _)
    have h₂ : SessOK w (aEnc ℓ Pt) A' Wd' P₁ (LKitE hw0 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (AdF idOf).adaptQ))) (fun ρ y => P₂ (.cons y ρ)) 0 := by
      refine sessOK_kitLiftE_qFree (liftQFree_of_pureStruct hQStr) (fun ρ _ _ => exprFitsW_of_pureStruct hQStr ρ) ?_ (fun ρ _ _ => Nat.le_of_eq (exprWork_liftReX_of_pureStruct Wd'.f hQStr ρ))
      exact fun ρ ⟨haux, hR, hq⟩ _ => by
        rcases ρ with _ | ⟨a, _ | ⟨s, _ | ⟨q, _ | _⟩⟩⟩; change q = _ at hq
        exact ⟨by change (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).wkTop1.eval _ = _; rw [Expr.wkTop1_eval, hq]; exact fig8AdaptQDF_eval_qenc t, haux, hR, hq⟩
    have h₃ : SessOK w (aEnc ℓ Pt) A' Wd' P₂ (LKitE hw0 (.fst (.var (.succ (.succ .zero))))) (fun ρ y => P₃ (.cons y ρ)) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) (fun ρ ⟨hqSrc, haux, hR, hq⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hR.2, hqSrc, haux, hq⟩) (fun _ _ _ => le_rfl)
    have hPc : ∀ ρ, P₃ ρ → SrcInv (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (ρs : Env [MirT, smDFQ ℓ Pt]) => aux = (idOf .A, idOf .B) ∧
          (∃ st, ρs.get .zero = CryptoGames.SM.mirrorEnc st ∧ MirrorReach (smMsgOK ℓ w Pt) (smCtOK ℓ w n q Pt) fig8CapNat qep' qFuel (k + 1) st) ∧
          ρs.get (.succ .zero) = dfToSrcQ t) (envTake3 ρ) := fun ρ ⟨⟨st, hs, hreach⟩, hqSrc, haux, _⟩ =>
      ⟨(idOf .A, idOf .B), .cons (CryptoGames.SM.mirrorEnc st) (.cons (dfToSrcQ t) .nil),
        by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; dsimp only [envTake3, envHd, envTl] at hs hqSrc haux ⊢; rw [hs, hqSrc, haux]; rfl,
        rfl, ⟨st, rfl, hreach⟩, rfl⟩
    have hRStr : ExprPureStruct (.pair (.letE (.fst (.var .zero)) (callAdaptR (AdF idOf).adaptR))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
        Expr FOps [mapTy M.fSort (Ty.prod (smDFR ℓ Pt) MirT), mapTy M.fSort MirT,
          mapTy M.fSort (smDFQ ℓ Pt), smDFAuxT ℓ Pt, σ₀, (fig8SmCodecDF ℓ Pt).Q] (Ty.prod (fig8SmCodecDF ℓ Pt).R σ₀)) :=
      .pair (.letE (.fst (.var .zero)) (exprPureStruct_renameM fig8AdaptRDF_pureStruct _)) (.pair (.snd (.var .zero)) (.var _))
    refine (kitSOK_compilePureAuxRed_handle M (AdF idOf) R' (B₄ := 0) h₁ h₂ h₃ hcore' hPc ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by simp)
    refine sessOK_kitLiftE_qFree (liftQFree_of_pureStruct hRStr) (fun ρ _ _ => exprFitsW_of_pureStruct hRStr ρ) ?_
      (fun ρ _ _ => Nat.le_of_eq (exprWork_liftReX_of_pureStruct Wd'.f hRStr ρ))
    exact fun ρ ⟨⟨_, _, haux, hq⟩, _, _, v, _, _, hv, ⟨st', hst', hreach'⟩, hout⟩ _ => by
      rcases ρ with _ | ⟨rv, _ | ⟨_, _ | ⟨_, _ | ⟨a, _ | ⟨_, _ | ⟨q, _ | _⟩⟩⟩⟩⟩⟩
      change q = _ at hq; change a = _ at haux; change rv = (ToVal (smDFR ℓ Pt) v.1, ToVal MirT v.2) at hv
      subst hq haux hv
      exact ⟨⟨rfl, st', by change ToVal MirT v.2 = _; rw [hst'], hreach'⟩,
        by dsimp only [Expr.eval, Env.get]; rw [Computational.Proofs.ReductionDsl.PureAuxMacroLift.callAdaptR_eval]; exact hout⟩
  · -- finish
    intro k _
    suffices ∀ (opM sampM qM) (cInit cHandle cFinish)
        (A' : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (ReI hw0))
        (Wd' : Computational.Proofs.WordRAM.Compile.DynSites.SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReI hw0)),
        let M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle
          (smDFSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps (smDFSrcIface ℓ Pt)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (smDFAuxT ℓ Pt) :=
          ⟨fSortSM ℓ Pt, opM, sampM, qM⟩
        let R' : CostedReduction (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
          (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
          .unit .unit .bool .bool := ⟨MirT, cInit, cHandle, cFinish⟩
        SessOK w (aEnc ℓ Pt) A' Wd'
          (SrcInv (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun (aux : (smDFAuxT ℓ Pt).denote) (_ : Env [MirT, .bool]) => aux = (idOf .A, idOf .B)))
          (LKitC hw0 (compilePureAuxComp M cFinish))
          (SrcPost (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
            (fun (aux : (smDFAuxT ℓ Pt).denote) (_ : Env [MirT, .bool]) => aux = (idOf .A, idOf .B)) (fun _ _ _ => True)) 0 →
        SessOK w (aEnc ℓ Pt) A' Wd' (fun ρ => Reach k (envHd ρ)) (LKitC hw0 (compilePureAuxRed M (AdF idOf) R').finish) (fun _ _ => True) 0 by
      exact this (MBun).opMacro (MBun).sampMacro (MBun).queryMacro R.init R.handle R.finish A Wd
        (srcOK_finishC'DFPaper idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) qFuel 3 qep'
          (fun aux _ => aux = (idOf .A, idOf .B)) (fun _ _ _ => True) (fun _ _ h => h) (fun _ _ _ => trivial)).sessOK
    intro opM sampM qM cInit cHandle cFinish A' Wd' M R' hcore'
    let Pin : Env [σ₀, .bool] → Prop := fun ρ => Reach k (envHd ρ)
    let P₁ : Env [smDFAuxT ℓ Pt, σ₀, .bool] → Prop := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Reach k (envHd (envTl ρ))
    let P₂ : Env [mapTy M.fSort (.bool : Ty (smDFSrcSig ℓ Pt)), smDFAuxT ℓ Pt, σ₀, .bool] → Prop :=
      fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B) ∧ Reach k (envHd (envTl (envTl ρ)))
    let P₃ : Env [mapTy M.fSort MirT, mapTy M.fSort (.bool : Ty (smDFSrcSig ℓ Pt)), smDFAuxT ℓ Pt, σ₀, .bool] → Prop :=
      fun ρ => (∃ st, envHd ρ = ToVal MirT (CryptoGames.SM.mirrorEnc st)) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
    have h₁ : SessOK w (aEnc ℓ Pt) A' Wd' Pin (LKitE hw0 (.snd (.var .zero))) (fun ρ y => P₁ (.cons y ρ)) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1, h⟩) (fun _ _ _ => le_rfl)
    have h₂ : SessOK w (aEnc ℓ Pt) A' Wd' P₁ (LKitE hw0 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (AdF idOf).adaptAOut))) (fun ρ y => P₂ (.cons y ρ)) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ h _ => h) (fun _ _ _ => le_rfl)
    have h₃ : SessOK w (aEnc ℓ Pt) A' Wd' P₂ (LKitE hw0 (.fst (.var (.succ (.succ .zero))))) (fun ρ y => P₃ (.cons y ρ)) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => trivial) (fun ρ ⟨haux, _, st, hs, _⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨⟨st, hs⟩, haux⟩) (fun _ _ _ => le_rfl)
    have hPc : ∀ ρ, P₃ ρ → SrcInv (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux (_ : Env [MirT, .bool]) => aux = (idOf .A, idOf .B)) (envTake3 ρ) :=
      fun ρ ⟨⟨st, hs⟩, haux⟩ => by
        rcases ρ with _ | ⟨s, _ | ⟨b, _ | ⟨a, _⟩⟩⟩; change s = _ at hs; change a = _ at haux
        exact ⟨(idOf .A, idOf .B), .cons (CryptoGames.SM.mirrorEnc st) (.cons b .nil), by change Env.cons s (.cons b (.cons a .nil)) = _; rw [hs, haux]; rfl, rfl⟩
    have h₄ : SessOK w (aEnc ℓ Pt) A' Wd'
        (fun ρ => P₃ (envTl ρ) ∧ SrcPost (S₁ := smDFSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
          (fun aux (_ : Env [MirT, .bool]) => aux = (idOf .A, idOf .B)) (fun _ _ _ => True) (envTake3 (envTl ρ)) (envHd ρ))
        (LKitE hw0 (.letE (.var .zero) (Expr.wkTop1 (AdF idOf).adaptOut))) (fun _ _ => True) 0 :=
      sessOK_kitLiftE_qFree rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    exact (kitSOK_compilePureAuxRed_finish M (AdF idOf) R' (Qout := fun _ _ => True) h₁ h₂ h₃ hcore' hPc h₄).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

omit [BitCodec Pt] [Inhabited Pt] in
private theorem challSimDF_clamped_eq (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) (qep0 q : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep0 q).challSimDF =
      compilePureAuxRed MBun (AdF (idsOf idA idB)) (CryptoGames.SM.challSimDF'PaperProg q 3 (min qep0 (q + 4) + 1)) := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep0 ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle, v1SessionRedsHaltedRaw_eq, Nat.min_eq_left hle]
    dsimp only [v1SessionRedsPaper, challSimDF'PaperAtomicProg, Computational.Proofs.SessionCostedFig8.Bundles.compileSmDFAtomic]
    rw [guardRed_pos hℓ]; rfl
  · have hgt : q + 4 < qep0 := Nat.lt_of_not_ge hle
    rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt, v1SessionRedsHaltedRaw_eq, Nat.min_eq_right (Nat.le_of_lt hgt)]
    dsimp only [v1SessionRedsPaper, challSimDF'PaperAtomicProg, Computational.Proofs.SessionCostedFig8.Bundles.compileSmDFAtomic]
    rw [guardRed_pos hℓ]; rfl

end Core

/-! ## 4. Main export: concrete `DFSimPkg` for `(v1SessionRedsHaltedClamped …).challSimDF` -/

/-- **Complete, closed, sorry-free `DFSimPkg` for `#53` (`challSimDF`, `SESS-ODF-3`)** on
`(v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF`. -/
noncomputable def challSimDF_dfSimPkg {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧ fig8DFQueryFit ℓ n t)
    (hxDI : 300006 ≤ xDI) (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS) :
    DFSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_at w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (OuterDFSliceInst.dfSessQueryCode_tight w (pos_of_ramWordWindow hWin) (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      Q_in q xDI xDS xDF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      (dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        w (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) :=
    df_gsuppFiniteAll_at (ℓ := ℓ) (w := w) (capPrim := outerPrimCap ℓ) (capNat := fig8CapNat) hLaw
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8DFAnsCap ℓ q n)
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt := fun p => (hPtEq p).le
  have hFitIO := deliverFitIO_of_slice hWin hℓ hW
  have hSendLeQ : sessSendMaxF8 ℓ ≤ sessQueryMaxF8 ℓ n := by
    change 36 * ℓ + 2 ^ 20 ≤ 2 * n + 36 * ℓ + 2 ^ 22; exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hQLeSlot : sessQueryMaxF8 ℓ n ≤ sessQueryMaxSlot ℓ n := by
    change 2 * n + 36 * ℓ + 2 ^ 22 ≤ 4 * n + 72 * ℓ + 2 ^ 24 + 2 ^ 16
    exact (Nat.add_le_add (Nat.add_le_add (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by norm_num))).trans (Nat.le_add_right _ _)
  have hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := fun t ht => by
    obtain ⟨hnf, hfit⟩ := hQin t ht
    have hqLen : (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := by
      rcases t with (((((_ | _) | _) | _) | _) | _)
      · exact hfit.trans hSendLeQ
      · exact hfit.trans hSendLeQ
      all_goals exact hfit
    have hslot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
    have h1 : sessQueryMaxSlot ℓ n ≤ 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) hw0))))
    exact valFitsW_qenc_of_natFieldsFit_and_fits t hnf (Nat.lt_of_le_of_lt (hqLen.trans (hQLeSlot.trans h1)) hslot)
  let qep0 := min qep (q + 4)
  have hReg := mirrorRegime_of_slice hWin.1 (qep' := qep0 + 1) (by omega) hq32
  have hT := kitSessTriple_challSimDF_core (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hWin.1 hWin.2 hℓ (idsOf idA idB) hfin hPtLe hPt (by omega : q ≤ q + 2) hReg hFitIO Q_in (fun t ht => (hQin t ht).2) hQinVal hxDS
  have hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (fun o => Computational.Proofs.WordRAM.Session.Fig8ExtCode.fig8UnliftedOpB o = true)
      (compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) (smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (CryptoGames.SM.challSimDF'PaperProg q 3 (qep0 + 1))) := by
    have hcl := v1SessionRedsHaltedClamped_challSimDF_redOps (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep0 q
    rw [challSimDF_clamped_eq hℓ idA idB qep0 q, Nat.min_eq_left (min_le_right qep (q + 4))] at hcl; exact hcl
  have hpkg := (DFSimPkg.of_kitTriple hWin.1 hWin.2 hfin _ _ hOps hQinVal _ hT).mono_bounds hxDI le_rfl (Nat.zero_le xDF)
  have hqcEq : dfSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat =
      OuterDFSliceInst.dfSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      w hw0 (outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat := by
    dsimp only [dfSessQueryCode_tight, OuterDFSliceInst.dfSessQueryCode_tight]; congr 1
  rw [challSimDF_clamped_eq (Pt := Pt) (ℓ := ℓ) hℓ idA idB qep q, ← hqcEq]
  exact hpkg

end Computational.Proofs.WordRAM.Session.ChallSimDFKitTriple
