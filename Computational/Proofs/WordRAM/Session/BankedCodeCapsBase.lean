/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import CkaG, FsG, PrngG, and sessionRAMTimeMax appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl, TEmbed, WireBij, and liftC appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compLitW, compNodes, exprLitW, and exprNodes appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall appears in exported compileDynFig8Base_staticCaps signature
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import CompOps, ExprOps, and RedOps appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileCodec  -- proof-setup: allow-public-import CodecCode appears in exported compileDynFig8Base_staticCaps signature
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode, QueryL, QueryR, and QueryW appear in exported Fig8BaseQCCaps and QC cap signatures
public import Computational.Proofs.WordRAM.Compile.LiftOpsOn  -- proof-setup: allow-public-import TblPostOps appears in exported opQTbl_sum_tblPostOps signature
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampC, and reSampR appear in exported signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import advQuerySitesAux appears in exported advQuerySitesAux_length_le and compileDynFig8Base_staticCaps signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed appears in exported dynFig8SingleRed_lifted_sums signature
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8FB and dynFig8HB appear in exported fig8_hWidth_consequences signature
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import compileFig8Adv, dropSamplePtC, fig8ToSessOps, inlOpsC, inlOpsE, isSamplePt, liftSessBaseRed, noSamp, ptStbl, sessBaseIface, sessPtIface, sessReSampFn, and withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import mkSessQueryCodeOfChal, mkSessRedParams, and reSampQC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode, fig8SmallHmacOpB, and sessSmallTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes appears in exported lifted-sum signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import ckaQC, fsQC, and prngQC appear in exported QC cap signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap and fsAnsCap appear in exported fig8_hWidth_consequences signature
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import pureCodeCapB and fig8CodeCapOpB appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaPrngAnsCap, ckaSessQueryCode_opCap, mkSessQueryCodeOfChal_opCap, sessOpAnsCap, and sessOpOfBaseTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import nativeRC appears in exported compileDynFig8Base_staticCaps signature
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.DynFsHolesBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
import Computational.Proofs.WordRAM.Session.SimDynCodeSums

/-!
# Shared Banked Transducer Code-Cap Infrastructure (`Session/BankedCodeCapsBase`)

**Not trusted.** Shared foundation extracted from `Fig8DynSessionBudgets` and
`OuterDFBankedCodeCaps`:

* `§1` `advQuerySitesAux_length_le`, `pureCodeCapB_cost_le`, `fig8CodeCapOpB_imp_smallHmac`, and
  `redOps_fig8Cap_elimDynRed_of_inst`.
* `§2` `sessPureOpWK`, operator-preservation helpers (`exprOps_inlOps_vac`, `exprOps_inrOps_vac`,
  `opQTbl_sum_tblPostOps`, `exprOps_inlOpsE_local`, `compOps_inlOpsC_local`,
  `compOps_dropSamplePtC_local`), and `reSamp_liftFig8_opWK_le`.
* `§3` Unified `Fig8BaseQCCaps`, `fig8_hWidth_consequences`, `qc_width_bounds`, pointwise
  combinators (`capForOf`, `mkBaseQCCaps_of_pointwise`, `capAt_le_192`,
  `mkSessQueryCodeOfChal_opCap_fields`, `mkOpCapQCCaps`, `mkOpCapQCCaps_of_pointwiseR`), and
  shared CKA / PRNG / FS query-code cap theorems.
* `§4` Lifted 3-phase `compNodes` and `compLitW` sums (`dynFig8SingleRed_lifted_sums`,
  `elimDynRed_lifted_sums` via `SimDynCodeSums.elimDynRedSess_lifted_sums_of_src_sums`).
* `§5` Shared static code-cap master theorem `compileDynFig8Base_staticCaps`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG FsG PrngG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMInstr RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  atomicCurveCheckOps atomicFig8Ops atomicPtDecOps atomicPureOps atomicSessionOps atomicSig
  atomicSpqrKemOps bits ckaTargetIface fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedCodeCapsBase

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed WireBij liftC)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extWOp_K compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW
  asmExtLC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynFsHolesBase (fig8ToSessOps_elimDynRed
  fig8ToSessOps_instDynRed inlOpsExtRed)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy elimDynRed
  instDynRed pureOpLiftFig8 pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed dynPureAuxBind
  dynPureAuxInit mkInitOnlyDynRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8FB dynFig8HB)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compNodes_renameM)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  compileSessAdv dropSamplePtC fig8ToSessOps inlOpsC inlOpsE inlOpsRed isSamplePt liftSessBaseRed
  noSamp ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal mkSessRedParams
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessBaseSampCode_L sessBaseSampCode_W
  sessPureExtCode sessPureExtCode_extL)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_inlOpsC_eq compNodes_reSampC_eq
  fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (ckaSessQueryCode_queryL
  ckaSessQueryCode_queryR ckaSessQueryCode_queryW clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  fig8SmallHmacOpB nativeRC_pcCaps prngSessQueryCode_queryL prngSessQueryCode_queryR
  prngSessQueryCode_queryW reSamp_liftFig8_queriesIn_small sessSmallTag)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8FB fig8HB fig8TS
  fig8_hWidth fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsSessQueryCode_tight
  fsSessQueryCode_tight_queryL fsSessQueryCode_tight_queryR fsSessQueryCode_tight_queryW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (fig8CodeCapOpB pureCodeCapB)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_liftC_le compLitW_reSampC
  compLitW_renameM sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (compLitW_dropSamplePtC_f8
  elimDynRedSess_lifted_sums_of_src_sums gRedBounded_src_sums)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

/-! ## §1. Query-Site & Syntactic Operator Code-Cap Corollaries -/

/-- `advQuerySitesAux` never exceeds the instruction count of `xs`. -/
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, i :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases i <;> simp only [advQuerySitesAux, List.length_cons] <;> omega

/-- Every `pureCodeCapB`-satisfying `AtomicPureOp` has syntactic cost at most `74500`. -/
theorem pureCodeCapB_cost_le {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    {p : AtomicPureOp} (hp : pureCodeCapB p = true) :
    (atomicPureOps ℓ Pt).cost p ≤ 74500 := by
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  cases p with
  | pbytesLen w | bytesLen w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      have hb : bits (w : ℕ) ≤ 8 := bits_le_of_lt_two_pow (by decide) (by omega)
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | spqrStateSplit | encodeSessionRecord => simp [pureCodeCapB, compMFOpB] at hp
  | _ =>
      simp only [pureCodeCapB, decide_eq_true_eq, compLitK] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega

/-- `fig8CodeCapOpB` implies `fig8SmallHmacOpB`. -/
theorem fig8CodeCapOpB_imp_smallHmac {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (ho : fig8CodeCapOpB o = true) : fig8SmallHmacOpB o = true := by
  rcases o with (_ | (_ | o)) | _
  · rfl
  · rfl
  · cases o <;> exact ho
  · rfl

/-- Lifts `RedOps (fig8CodeCapOpB · = true)` from `instDynRed ... defaultIdKey defaultIdKey R_ext`
to `elimDynRed ... R_ext`. -/
theorem redOps_fig8Cap_elimDynRed_of_inst {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out}
    (h : RedOps (fun o => fig8CodeCapOpB o = true)
      (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext)) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext) :=
  redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ hx => hx.2) defaultIdKey defaultIdKey h

/-! ## §2. Cost-Light `sessPureOpWK` and Lifted `RedOps` -/

/-- Cost-light `.op` wide-bit bound (`6922 + 2 * cost`) lifted along `.inl` to `atomicSessionOps`. -/
@[expose] def sessPureOpWK (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (fun _ => 0)) (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

/-- `Expr.inlOps` preserves `ExprOps` along a predicate implication. -/
theorem exprOps_inlOps_vac {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) (h : ExprOps P e) : ExprOps Q (e.inlOps (O₂ := O₂)) := by
  induction e with
  | op _ _ ih => exact ⟨hPQ _ h.1, ih h.2⟩
  | _ => simp_all [Expr.inlOps, ExprOps]

/-- `Expr.inrOps` preserves `ExprOps` along a predicate implication. -/
theorem exprOps_inrOps_vac {S : Sig} {O₁ O₂ : Ops S} {P : O₂.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inr o)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₂ Γ t) (h : ExprOps P e) : ExprOps Q (e.inrOps (O₁ := O₁)) := by
  induction e with
  | op _ _ ih => exact ⟨hPQ _ h.1, ih h.2⟩
  | _ => simp_all [Expr.inrOps, ExprOps]

/-- `OpQTbl.sum` preserves `TblPostOps`. -/
theorem opQTbl_sum_tblPostOps {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {P : (Ops.sum O₁ O₂).Op → Prop} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : TblPostOps (fun o => P (.inl o)) t₁) (h₂ : TblPostOps (fun o => P (.inr o)) t₂) :
    TblPostOps P (OpQTbl.sum t₁ t₂)
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      have h1 := h₁ o ho
      dsimp only [OpQTbl.sum] at h ⊢
      revert h ho h1
      cases t₁ o with
      | none => intro h; exact nomatch h
      | some io => intro _ _ h1; exact exprOps_inlOps_vac (fun _ hx => hx) io.post h1
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      have h2 := h₂ o ho
      dsimp only [OpQTbl.sum] at h ⊢
      revert h ho h2
      cases t₂ o with
      | none => intro h; exact nomatch h
      | some io => intro _ _ h2; exact exprOps_inrOps_vac (fun _ hx => hx) io.post h2

/-- `inlOpsE` preserves `ExprOps` along a predicate implication. -/
theorem exprOps_inlOpsE_local {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) (h : ExprOps P e) : ExprOps Q (inlOpsE (O₂ := O₂) e) := by
  induction e with
  | op _ _ ih => exact ⟨hPQ _ h.1, ih h.2⟩
  | _ => simp_all [inlOpsE, ExprOps]

/-- `inlOpsC` preserves `CompOps` along a predicate implication. -/
theorem compOps_inlOpsC_local {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t)
    (h : CompOps P c) : CompOps Q (inlOpsC (O₂ := O₂) c) := by
  induction c <;> simp_all [inlOpsC, CompOps, exprOps_inlOpsE_local hPQ]

/-- `dropSamplePtC` preserves `CompOps`. -/
theorem compOps_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hc | exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_local c h.1 hc.1, compOps_dropSamplePtC_local k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_local c h.1 hc.2.1, compOps_dropSamplePtC_local d h.2 hc.2.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc
  | _, _, .anyM _ _ b, h, hc | _, _, .mapM _ _ b, h, hc => ⟨hc.1, compOps_dropSamplePtC_local b h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_local p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ fn, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_local fn h hc.2.2⟩

/-- Lifts pre-lift `fig8CodeCapOpB` coverage to post-lift `sessPureOpWK ≤ 160000` on
`reSampR f (liftSessBaseRed ... (fig8ToSessOps K decT R₀))`. -/
theorem reSamp_liftFig8_opWK_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) {ιW : Type} {W : OracleSpec ιW} {C : Crypto}
    {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out}
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀) :
    RedOps (fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))) := by
  let P_sess : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o ≤ 160000
  have hTbl : TblPostOps P_sess (sessTblL ℓ Pt W C K Dh encPt encT decT lam) :=
    opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _
      (opQTbl_sum_tblPostOps _ _ (fun _ h => nomatch h)
        (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
      (fun o _ => by cases o <;> trivial))
      (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
      (fun o _ => by cases o <;> trivial)
  have hStep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) (hNS),
      CompOps (fun o => fig8CodeCapOpB o = true) c → CompOps P_sess (reSampC f (dropSamplePtC
        (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ hNS)) := fun c hNS hc => by
    refine (compOps_reSampC f P_sess _).2 (compOps_dropSamplePtC_local _ hNS (compOps_liftC hTbl _
      (CompOps.mono (fun _ hx => Or.inr hx) _ (compOps_inlOpsC_local (P := fun o => P_sess (.inl o))
        (fun _ hx => hx) _ (compOps_inlOpsC_local (fun o ho => ?_) c hc)))))
    rcases o with (p | _) | _
    · have hp := pureCodeCapB_cost_le (Pt := Pt) hℓ ho
      change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 160000
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact ⟨hStep R₀.init _ hOps.1, hStep R₀.handle _ hOps.2.1, hStep R₀.finish _ hOps.2.2⟩

/-! ## §3. Unified `Fig8BaseQCCaps` & Shared CKA/PRNG/FS Query-Code Caps -/

/-- Bundled `QueryW (2 ^ 192)`, `QueryL 4225` (on `clampQueryCode sessSmallTag qc`), and
`QueryR 32` hypotheses on `qc : QueryCode (sessBaseIface …)`. -/
structure Fig8BaseQCCaps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop where
  qW : QueryW (2 ^ 192) (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)
  qL : QueryL 4225 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (clampQueryCode sessSmallTag qc))
  qR : QueryR 32 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)

/-- Consequences of `fig8_hWidth`: `dynFig8FB`, `dynFig8HB`, `fsAnsCap`, and `fig8AnsCap` all fit
within `2 ^ 192`. -/
theorem fig8_hWidth_consequences {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    dynFig8FB ℓ n ≤ 2 ^ 192 ∧ dynFig8HB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fsAnsCap ℓ q n g₀ ≤ 2 ^ 192) ∧ (∀ g₀, fig8AnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (fig8_hWidth hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := by
    unfold Hmax
    exact Nat.le_add_right _ _
  have hHB : dynFig8HB ℓ n ≤ 2 ^ 192 := (hHB_hmax.trans (Nat.le_add_right _ _)).trans htot
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.add_pos_right (9 * w) (by decide)))).trans
      ((Nat.le_add_left _ (192 * n)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  refine ⟨(Nat.le_add_right (fig8FB ℓ n) (2 ^ 36)).trans hHB, hHB, fun g₀ => le_trans ?_ hBound,
    fun g₀ => le_trans ?_ hBound⟩
  · clear hWin hW htot hHB_hmax hHB hQM hTS hBound
    cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  · clear hWin hW htot hHB_hmax hHB hQM hTS hBound
    cases g₀ <;> dsimp only [fig8AnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

/-- Standard `≤ 2 ^ 192` bounds on `w`, `512`, `ptBitsOf Pt`, and `8 * ℓ`. -/
theorem qc_width_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) :
    w ≤ 2 ^ 192 ∧ 512 ≤ 2 ^ 192 ∧ ptBitsOf Pt ≤ 2 ^ 192 ∧ 8 * ℓ ≤ 2 ^ 192 := by
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  exact ⟨hWin.2.trans (by norm_num), h512, hPt.trans h512, by omega⟩

section QCCaps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt)

local notation "sBaseI" W:max I:max => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" W:max I:max => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
local notation "mkQC" => mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "mkQCOp" => mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

/-- Per-tag answer cap combining `capChal` on challenger tags with `sessOpAnsCap ℓ` on primitive ops. -/
@[expose] def capForOf {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (capChal : I.Tag → ℕ) : (sBaseI W I).Tag → ℕ
  | .inr (.inr g₀) => capChal g₀
  | g => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0

/-- Constructs `Fig8BaseQCCaps` from pointwise tag-matching `QueryW` / `QueryL` bounds and a
`QueryR 32` bound. -/
theorem mkBaseQCCaps_of_pointwise {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sBaseI W I)) (qcAt : (sBaseI W I).Tag → QueryCode (sBaseI W I))
    (hEq : ∀ g, qc.gQ g = (qcAt g).gQ g ∧ qc.lQ g = (qcAt g).lQ g ∧ qc.rQ g = (qcAt g).rQ g)
    (hW : ∀ g, QueryW (2 ^ 192) (reSampQC (sReFn W I) (qcAt g)))
    (hL : ∀ g, QueryL 4225 (reSampQC (sReFn W I) (clampQueryCode sessSmallTag (qcAt g))))
    (hR : QueryR 32 (reSampQC (sReFn W I) qc)) : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc :=
  ⟨⟨fun g => by obtain ⟨hg, hl, hr⟩ := hEq g; have h := (hW g).primW g; dsimp only [reSampQC] at h ⊢; rwa [hg, hl, hr]⟩,
   ⟨fun g => by obtain ⟨_, hl, _⟩ := hEq g; have h := (hL g).len_le g; dsimp only [reSampQC, clampQueryCode] at h ⊢; rwa [hl]⟩,
   hR⟩

omit [BitCodec Pt] in
include hℓ in
/-- Every session primitive op answer cap fits within `2 ^ 192`. -/
theorem capAt_le_192 {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sBaseI W I).Tag) :
    (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) ≤ 2 ^ 192 := by
  cases sessOpOfBaseTag g with
  | none => exact Nat.zero_le _
  | some o =>
      dsimp only
      have := sessOpAnsCap_le_primCap ℓ o
      have : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
      omega

/-- Pointwise field identity between `mkSessQueryCodeOfChal_opCap` and `mkSessQueryCodeOfChal`
evaluated at `capForOf`. -/
theorem mkSessQueryCodeOfChal_opCap_fields {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capChal : I.Tag → ℕ)
    (chalOp : QueryCode I) (chalAt : ℕ → QueryCode I)
    (hChal : ∀ g₀, chalOp.gQ g₀ = (chalAt (capChal g₀)).gQ g₀ ∧
      chalOp.lQ g₀ = (chalAt (capChal g₀)).lQ g₀ ∧ chalOp.rQ g₀ = (chalAt (capChal g₀)).rQ g₀)
    (g : (sBaseI W I).Tag) :
    (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp).gQ g =
      (mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
        (chalAt (capForOf C K Dh encPt encT decT lam capChal g))).gQ g ∧
    (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp).lQ g =
      (mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
        (chalAt (capForOf C K Dh encPt encT decT lam capChal g))).lQ g ∧
    (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp).rQ g =
      (mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
        (chalAt (capForOf C K Dh encPt encT decT lam capChal g))).rQ g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀)
  · exact nomatch hh
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases s with _ | _ | (_ | _ | _ | _) <;> exact ⟨rfl, rfl, rfl⟩
  · exact hChal g₀

include hℓ in
/-- Constructs `Fig8BaseQCCaps` for `mkSessQueryCodeOfChal_opCap` from uniform-cap `QueryW` / `QueryL`
bounds and a `QueryR 32` bound. -/
theorem mkOpCapQCCaps {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capChal : I.Tag → ℕ)
    (hCapChal : ∀ g₀, capChal g₀ ≤ 2 ^ 192) (chalOp : QueryCode I) (chalAt : ℕ → QueryCode I)
    (hChal : ∀ g₀, chalOp.gQ g₀ = (chalAt (capChal g₀)).gQ g₀ ∧
      chalOp.lQ g₀ = (chalAt (capChal g₀)).lQ g₀ ∧ chalOp.rQ g₀ = (chalAt (capChal g₀)).rQ g₀)
    (hW : ∀ c ≤ 2 ^ 192, QueryW (2 ^ 192) (reSampQC (sReFn W I) (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c))))
    (hL : ∀ c, QueryL 4225 (reSampQC (sReFn W I) (clampQueryCode sessSmallTag (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c)))))
    (hR : QueryR 32 (reSampQC (sReFn W I) (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp))) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp) := by
  have hcapFor : ∀ g, capForOf C K Dh encPt encT decT lam capChal g ≤ 2 ^ 192 := fun g => by
    rcases g with g₁ | (g₂ | g₀)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inl g₁)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inr (.inl g₂))
    · exact hCapChal g₀
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
      (chalAt (capForOf C K Dh encPt encT decT lam capChal g)))
    (mkSessQueryCodeOfChal_opCap_fields hWin C K Dh encPt encT decT lam hI capChal chalOp chalAt hChal)
    (fun g => hW _ (hcapFor g)) (fun g => hL _) hR

include hℓ in
/-- Variant of `mkOpCapQCCaps` deriving `QueryR 32` from uniform-cap `QueryR 32` bounds. -/
theorem mkOpCapQCCaps_of_pointwiseR {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capChal : I.Tag → ℕ)
    (hCapChal : ∀ g₀, capChal g₀ ≤ 2 ^ 192) (chalOp : QueryCode I) (chalAt : ℕ → QueryCode I)
    (hChal : ∀ g₀, chalOp.gQ g₀ = (chalAt (capChal g₀)).gQ g₀ ∧
      chalOp.lQ g₀ = (chalAt (capChal g₀)).lQ g₀ ∧ chalOp.rQ g₀ = (chalAt (capChal g₀)).rQ g₀)
    (hW : ∀ c ≤ 2 ^ 192, QueryW (2 ^ 192) (reSampQC (sReFn W I) (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c))))
    (hL : ∀ c, QueryL 4225 (reSampQC (sReFn W I) (clampQueryCode sessSmallTag (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c)))))
    (hR : ∀ c, QueryR 32 (reSampQC (sReFn W I) (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c)))) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp) :=
  mkOpCapQCCaps hWin hℓ C K Dh encPt encT decT lam hI capChal hCapChal chalOp chalAt hChal hW hL
    ⟨fun g => by
      obtain ⟨_, _, hr⟩ := mkSessQueryCodeOfChal_opCap_fields hWin C K Dh encPt encT decT lam hI capChal chalOp chalAt hChal g
      dsimp only [reSampQC]
      rw [hr]
      exact (hR (capForOf C K Dh encPt encT decT lam capChal g)).req_le g⟩

include hℓ hPt in
/-- `Fig8BaseQCCaps` for `ckaSessQueryCode_opCap`. -/
theorem ckaOpCapQC_caps [Inhabited Pt] :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  exact mkOpCapQCCaps_of_pointwiseR hWin hℓ C K Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (fun _ => ckaPrngAnsCap) (fun _ => by change 2048 ≤ 2 ^ 192; norm_num) _ _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ hc => ckaSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ hwN h512 hPtN hℓN hc)
    (fun c => ckaSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ le_rfl)
    (fun c => ckaSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ (by decide : 3 ≤ 32))

include hℓ hPt in
/-- `Fig8BaseQCCaps` for `ckaQC`. -/
theorem ckaQC_caps :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let _ : Inhabited Pt := ⟨0⟩
  exact ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam

include hℓ hPt in
/-- `Fig8BaseQCCaps` for `prngQC`. -/
theorem prngQC_caps :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  exact mkOpCapQCCaps_of_pointwiseR hWin hℓ C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (fun _ => ckaPrngAnsCap) (fun _ => by change 2048 ≤ 2 ^ 192; norm_num) _ _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ hc => prngSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ hwN h512 hPtN hℓN hc)
    (fun c => prngSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ le_rfl)
    (fun c => prngSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ (by decide : 3 ≤ 32))

include hℓ hPt in
/-- `Fig8BaseQCCaps` for `fsQC`. -/
theorem fsQC_caps {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  obtain ⟨_, _, hfsAns, _⟩ := fig8_hWidth_consequences hWin hℓ hW
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fsAnsCap ℓ q n) fsCapNat)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun g => fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ C K Dh encPt encT decT lam g) hfsAns hfsCap)
    (fun g => fsSessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (capPrim := _) (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 le_rfl)
    ⟨fun g => (fsSessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (capPrim := match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
      (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 (by decide : 3 ≤ 32)).req_le g⟩

end QCCaps

/-! ## §4. Sum-of-3-Phases `compNodes` & `compLitW` -/

/-- `inlOpsE` preserves `exprLitW`. -/
theorem exprLitW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [inlOpsE, exprLitW, *]

/-- `inlOpsC` preserves `compLitW`. -/
theorem compLitW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    compLitW (inlOpsC (O₂ := O₂) c) = compLitW c := by
  induction c <;> simp only [inlOpsC, compLitW, exprLitW_inlOpsE, *]

section LiftedSums

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "sSig" => atomicSig ℓ Pt
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

/-- `compLitW` bound (`≤ 3 * compLitW c`) across `reSampC ∘ dropSamplePtC ∘ liftC ∘ inlOpsC ∘ inlOpsC`. -/
theorem compLitW_reSamp_drop_lift_le [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {K : MlKem} {decT : PublicKey → Option Pt} {I : Iface sSig (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp F8Ops (withAtomicSmp I) Γ t)
    (h : noSamp isSamplePt (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true) :
    compLitW (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h)) ≤
      3 * compLitW c := by
  rw [compLitW_reSampC]
  exact (le_of_eq_of_le (compLitW_dropSamplePtC_f8 _ h)
    ((compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans
      (by rw [compLitW_inlOpsC, compLitW_inlOpsC])))

/-- Lifted 3-phase `compNodes` and `compLitW` sums for `dynFig8SingleRed R_stat` (polymorphic in
game `G` and codec `Cd`). -/
theorem dynFig8SingleRed_lifted_sums {w n qep q qep' : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {K : MlKem} {decT : PublicKey → Option Pt}
    {I : Iface sSig (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G}
    {R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R_stat wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (dynFig8SingleRed R_stat)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes := by
  intro hw0 f R_re
  have hInitN : ∀ {t : Ty sSig} (c : Comp F8Ops (withAtomicSmp I) [.unit] t),
      compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := by
    intro _ c
    cases c with
    | bind c₁ _ =>
      cases c₁ with
      | ret _ =>
        dsimp only [dynPureAuxInit]
        unfold dynPureAuxBind
        split <;> (simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega)
      | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega
    | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega
  have hInitL : ∀ {t : Ty sSig} (c : Comp F8Ops (withAtomicSmp I) [.unit] t),
      compLitW (dynPureAuxInit c) ≤ compLitW c := by
    intro _ c
    cases c with
    | bind c₁ _ =>
      cases c₁ with
      | ret _ =>
        dsimp only [dynPureAuxInit]
        unfold dynPureAuxBind
        split <;> (simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega)
      | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
    | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
  have hInitN₀ := hInitN R_stat.init
  have hInitL₀ := hInitL R_stat.init
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (dynFig8SingleRed R_stat)
  have hLI : compLitW R_re.init ≤ 3 * compLitW R_stat.init :=
    (compLitW_reSamp_drop_lift_le f _ _).trans (Nat.mul_le_mul_left 3 hInitL₀)
  have hLH : compLitW R_re.handle ≤ 3 * compLitW R_stat.handle := compLitW_reSamp_drop_lift_le f _ _
  have hLF : compLitW R_re.finish ≤ 3 * compLitW R_stat.finish := compLitW_reSamp_drop_lift_le f _ _
  dsimp only [R_re, f, dynFig8SingleRed, mkInitOnlyDynRed] at hNI hNH hNF hLI hLH hLF ⊢
  exact ⟨by omega, by omega⟩

/-- Lifted 3-phase `compNodes` and `compLitW` sums for `elimDynRed LiftF8 R_ext`, reduced directly
to `SimDynCodeSums.elimDynRedSess_lifted_sums_of_src_sums` via `fig8ToSessOps_elimDynRed` /
`fig8ToSessOps_instDynRed`. -/
theorem elimDynRed_lifted_sums {w n qep q qep' : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {K : MlKem} {decT : PublicKey → Option Pt}
    {I : Iface sSig (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G}
    (idA idB : IdentityKey) {R_ext : CostedReduction (dynExtOps F8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded (instDynRed LiftF8 idA idB R_ext) wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes := by
  intro hw0 f R_re
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  let R_sess_ext := inlOpsExtRed (O₂ := atomicSpqrKemOps ℓ Pt C K)
    (inlOpsExtRed (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) R_ext)
  have hInstEq := fig8ToSessOps_instDynRed K decT idA idB R_ext
  have hElimEq := fig8ToSessOps_elimDynRed K decT R_ext
  have hnSum' :
      compNodes (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_sess_ext).init +
      compNodes (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_sess_ext).handle +
      compNodes (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_sess_ext).finish ≤
      fig8SrcNodes := by
    change compNodes (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (inlOpsExtRed (inlOpsExtRed R_ext))).init +
      compNodes (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtRed (inlOpsExtRed R_ext))).handle +
      compNodes (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtRed (inlOpsExtRed R_ext))).finish ≤ fig8SrcNodes
    rw [← hInstEq]
    dsimp only [fig8ToSessOps, inlOpsRed]
    simpa only [compNodes_inlOpsC_eq] using hnSum
  have hlSum' :
      compLitW (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_sess_ext).init +
      compLitW (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_sess_ext).handle +
      compLitW (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_sess_ext).finish ≤
      4 * fig8SrcNodes := by
    change compLitW (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (inlOpsExtRed (inlOpsExtRed R_ext))).init +
      compLitW (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtRed (inlOpsExtRed R_ext))).handle +
      compLitW (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtRed (inlOpsExtRed R_ext))).finish ≤ 4 * fig8SrcNodes
    rw [← hInstEq]
    dsimp only [fig8ToSessOps, inlOpsRed]
    simpa only [compLitW_inlOpsC] using hlSum
  have hSess := elimDynRedSess_lifted_sums_of_src_sums (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (W := W) (I := I)
    idA idB hnSum' hlSum'
  dsimp only [R_sess_ext] at hSess
  rw [← hElimEq] at hSess
  dsimp only [R_re, reSampR]
  simpa only [compNodes_reSampC_eq, compLitW_reSampC] using hSess

end LiftedSums

/-! ## §5. Shared Static Code-Cap Master Theorem for Compiled Dynamic `Fig8` / `OuterDF` Reductions -/

/-- Generic static register, instruction-length, `descBits`, and query-site bounds for
`compileFig8Adv ... (mkSessRedParams ... cc FB HB dst xI xS xF) R₀` whenever `cc` satisfies
`CodecSmall cc (2 ^ 192)`, `desLen ≤ 3600`, `serLen ≤ 2000`, `FB ≤ 2 ^ 192`, `HB ≤ 2 ^ 192`, and
`dst = 4`. Shared by both `Fig8DynSessionBudgets.compileDynFig8Red_codeCaps` and
`OuterDFBankedCodeCaps.compileDynOuterDFRed_codeCaps`. -/
theorem compileDynFig8Base_staticCaps {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ)
    (hCodecSmall : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192) (hDst : dst = 4)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀)
    (hSums : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
      compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileFig8Adv w
      (mkSessRedParams w hw0 qc
        (nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (sessBaseExtCodeC w hw0 qc)
          (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
          cc FB HB dst xI xS xF)) R₀
    T.r = 16 ∧
    T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42 ∧
    T.descBits ≤ 2 ^ 55 ∧
    (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.finishP).length < 2 ^ 64 := by
  subst hDst
  intro hw0 T
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, _, _⟩ := qc_width_bounds hWin hℓ hPt
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2
    omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let rc := nativeRC E_sess EC_re R_re cc FB HB 4 xI xS xF
  have hSmHmac : RedOps (fun o => fig8SmallHmacOpB o = true) R₀ :=
    ⟨CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.init hOps.1,
     CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.handle hOps.2.1,
     CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.finish hOps.2.2⟩
  have hSmall := reSamp_liftFig8_queriesIn_small f hSmHmac
  have hTeq : T = compileRedB 35 w E_sess EC_c R_re rc := by
    dsimp only [T, compileFig8Adv, compileSessAdv, mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc FB HB 4 xI xS xF,
      ← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re rc hSmall
  rw [hTeq]
  obtain ⟨hnSum, hlSum⟩ := hSums
  have hEW : ExtWOp N (sessPureOpWK ℓ Pt) E_sess :=
    sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (compEMF_extWOp_K ℓ Pt w hw64 hN15 hwN))))
  have hEL := sessPureExtCode_extL ℓ Pt C K Dh encPt encT decT lam w hw64 (C_L := 4225) le_rfl
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512) (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtLC 4225 EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtLC _ _ concreteCompMapCfmCode (by decide)
      (sessBaseSampCode_L (by omega) (by decide)) hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hLenI_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.init
  have hLenH_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.handle
  have hLenF_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.finish
  have hLenI_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init hSmall.init).1
  have hLenH_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle hSmall.handle).1
  have hLenF_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish hSmall.finish).1
  have hReqC : ∀ {Γ t} (c : Comp _ _ Γ t), compReq E_sess EC_c c ≤ 32 * compNodes c := fun c => by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess c]
    exact sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR c
  have hReqI_c := hReqC R_re.init
  have hReqH_c := hReqC R_re.handle
  have hReqF_c := hReqC R_re.finish
  have hSrcVal : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hNSumNum : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 562037024 := by
    rw [hSrcVal] at hnSum
    omega
  have hLSumNum : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 210763776 := by
    rw [hSrcVal] at hlSum
    omega
  have hpcCaps := nativeRC_pcCaps (cP := 5700) (dst := 4) (xI := xI) (xS := xS) (xF := xF)
    hN15 E_sess EC_re R_re cc hCodecSmall hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI_eq]
        have : 1 + 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; rw [hLenH_eq]
        have : 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]
        have : 3600 + 5 + 4225 * 562037024 + 3 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
  have hOpW := reSamp_liftFig8_opWK_le (K := K) (decT := decT) (W := W) hℓ f hOps
  obtain ⟨hDesc, hLen⟩ := compileRedB_sessStaticOK_of (B := 35) (w := w) (N := N) (C := 4225)
    (cP := 5700) (D := 4) (Qr := 32) (Nn := 562037024) (Lw := 210763776) (Wop := 160000)
    E_sess EC_c R_re rc hN15 (by dsimp only [N]; norm_num) hwN (by decide) hEW hECW hEL hECL
    (fun pc hpc => hpcCaps pc (by simpa [rc] using hpc)) ⟨le_rfl, le_rfl, le_rfl⟩
    ⟨hReqI_c, hReqH_c, hReqF_c⟩ hOpW hNSumNum hLSumNum
    (by dsimp only [N]; norm_num) (by dsimp only [N]; norm_num) (by norm_num) (by norm_num)
  have h42_64 : (2 : ℕ) ^ 42 < 2 ^ 64 := by norm_num
  have hqi := advQuerySitesAux_length_le 0 (compileRedB 35 w E_sess EC_c R_re rc).initP
  have hqh := advQuerySitesAux_length_le 0 (compileRedB 35 w E_sess EC_c R_re rc).handleP
  have hqf := advQuerySitesAux_length_le 0 (compileRedB 35 w E_sess EC_c R_re rc).finishP
  exact ⟨rfl, hLen, hDesc, by omega, by omega, by omega⟩

end Computational.Proofs.WordRAM.Session.BankedCodeCapsBase
