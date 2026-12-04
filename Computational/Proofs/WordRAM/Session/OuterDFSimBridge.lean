/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon  -- proof-setup: allow-public-import dummyBoolSessionRed appears in exported theorem dummyBoolSessionRed_outerSimPkg
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import dfTightChalWeight, sLayPtK, and liftReC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap  -- proof-setup: allow-public-import smRTFitsTS, SOKD, sessGateHooks, and sessPhaseCodecCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerFB, outerHB, outerDst, outerDFXS, outerSessTD, outerSessTS, outerSessXI, outerSessXS, outerSessXF, f8SessQueryCodeAll_tight, and dfSessQueryCodeAll_tight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, fig8ChalAnsA_opCap, dfChalAnsA_opCap, f8SessQueryCodeAll_opCap, and dfSessQueryCodeAll_opCap appear in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared `simFig8` / `simDeliverForge` Phase-Codec, `1600`-Factor `DynKit`, All-Tag `XQ`, and `OuterSimPkg` Bridge (`Session/OuterDFSimBridge`, AR)

**Not trusted.** Provides the shared Word-RAM simulation infrastructure consumed by both
`OuterDFSimSOK` (`SESS-ODF-1`: `simFig8`) and `OuterDFSimDFSOK` (`SESS-ODF-2`: `simDeliverForge`):

1. **Tight `66`-slope `SessG ℓ` phase deserializer (`leftTagTD65`, `leftTagPhaseDesOK_tight`,
   `smQT_phaseDesOK_tight`, `sessPhaseCodec_natHoles_tight`) (`§1`)**:
   * Replaces `ntag_cost` (`~1460 * n`) with `Fig8TightCodecs.ntag_cost_65` (`65 * |pay|`) on the
     list-free `smQTagLay ℓ Pt`, discharging `cc.tD = outerSessTD n = 70 * n + 2 ^ 20` directly on
     `sessPhaseCodecCode` with zero instruction changes.
2. **Unconditional `1600`-factor `sessSpqrExtCode` kit at `atomicSpqrStateSplitTbl` (`§2`)**:
   * `sessSpqrExtCode_opTableOKSize_1600`, `sessSpqrExtCode_extR_split`, `sessSpqrDynKit1600`,
     `sessCw1600` (`:= 2 * sessCw`), `sessBigL1600`, `dynX_sess1600_le_of_sokd`,
     `SessOK.of_sokd_1600`, `sessSpqr_compReq_le_size` (`≤ 832 * cm.size`), and
     `reSamp_liftSessBaseRed_cost_le` (`≤ 20 * R.*.cost`).
3. **All-32-tag `XQ + 6` bounds (`mkSessQueryCodeAll_cap_prim_XQ_le`, `f8ChalQC_tight_XQ_le`,
   `f8SessQueryCodeAll_tight_XQ_le`, `dfSessQueryCodeAll_tight_XQ_le`) (`§3`)**:
   * Covers all 31 flat primitive tags (`97 * |encode q|`), `.spqr .spqrChainAddEpoch`
     (`4097 * |encode q|`), and all `SMTag` / `SMTagDF` challenger tags (`68 * capTag g₀` on arms
     0/1, `9000 * capTag .cr` on `.cr`).
4. **Shared `OuterSimPkg` & `outerSimPkg_to_sessAdvSimHoles` (`§4`)**:
   * Reduces `SessAdvUnliftSimHoles` for any `SessG ℓ` reduction `R` compiled with `sessSpqrExtCode`
     + `sessPhaseCodecCode` + `nativeRC` at `(outerFB, outerHB, outerDst, outerSessTD, outerSessTS,
     outerSessXI, outerSessXS, outerSessXF)` to `OuterSimPkg` (`OuterSimPkg.of_sessOK` +
     `dummyBoolSessionRed_outerSimPkg`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G SessG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMInstr RAMMacros RAMProgram
  RAMWidthOK RAMWordWindow TransducerWireSpec nativeWire packBits ramQueryIOK ramTime ramTime0
  ramTimeK wordsFor)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops SMTag SMTagDF Sig Ty
  atomicPureOps atomicSessionOps atomicSig e2eSessionCodec fig8SmIface fig8SmIfaceDF
  smQenc smQT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.OpQuery (PostLe TEmbed WireBij liftC liftC_cost_le
  postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (withInlineE_extR withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW gsupp numRegs
  regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le rR)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr_sound)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK LayoutOK fits_mono regC regSt regT
  regX)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bigW dynX_le_compSum_opCharge)
open Computational.Proofs.WordRAM.Form1.ByteRange (RX aExpr_calls)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.Des (TagW ntag)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListTag)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth)
open Computational.Proofs.WordRAM.Native.Layout (TagLay TagOK tagPay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl spqrCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat prefixedFlatSer prefixedFlatSer_time_le regQ_ge13
  spqrOpFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessBaseExtCodeC_extRC)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr fig8CapNat fig8ChalAnsA_at
  fig8ChalAnsA_at_prim fig8Cod_adm_ne_cr fig8CrRawT fig8CrRawT_adm
  sharedWF_f8_imp_fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams dropSamplePtC
  dropSamplePtC_cost isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl reSampEC
  sessBaseIface sessBaseWireBij sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampEC_sessBaseExtCodeC_eq reSampQC
  sessBaseExtCodeC sessPureOpSz sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles
  atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (layConst65
  layConst65_sLayPt_eq mkSessQueryCodeAll_cap ndesTD65 noListLay_sLayPt_eq ntag_cost_65 sLayPtC65
  tagConst65)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8
  sessionClassesAbs sharedWF_df sharedWF_f8)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost dfChalAnsA_at dfChalAnsA_at_prim
  dfDefault_chalAns_at sharedWF_df_imp_dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (crPostExpr_cost_le
  dfChalQC_tight_XQ_le dfTightChalWeight flatTimeUpper layK_sLayPt_eq
  mkSessQueryCodeOfChal_cap_prim_XQ_le sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesOK boolPhaseSerNatOKP
  leftTagBits leftTagPhaseDesCode leftTagPhaseDesLen nativeWire_decodeOut_encode ndesLeftTagCode
  ndesLeftTagCode_length ndesLeftTagLen ndesLeftTag_ok nw_desFOKN_bs qfree_ndesLeftTagCode
  rdLeftTagTime rdLeftTagTime_le sessPhaseCodecCode smQTagLay smQTagLay_depth smQTagLay_tagOK
  smQTagLay_tagW smQTPhaseDesCode smQTPhaseDesLen smQT_natLeavesFit smQ_bits_eq smQenc_layEnc_len_le
  smRTFitsTS smRTFlatConst smRT_decR smRT_serNatOKP unitPhaseDesOK unitPhaseSerNatOKP
  valFitsW_of_natLeavesFit)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits_add spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (exprCalls_true sitesOK_true)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB sessRedGenOK1_spqrExtCode
  sessSpqrExtCode sessSpqrExtCode_extOKOn_false
  v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
  v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCodeAll_opCap_queryR dfSessQueryCodeAll_tight f8ChalQC_tight35 f8SessQueryCodeAll_opCap_queryR f8SessQueryCodeAll_tight fits_fig8AnsCap fits_fig8CapNat fits_fig8DFAnsCap fits_outerPrimCap outerDFParams outerDFXS outerDst outerFB outerHB outerPrimCap outerSessTD outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  dfSessQueryCodeAll_opCap_ok f8SessQueryCodeAll_opCap f8SessQueryCodeAll_opCap_ok
  fig8ChalAnsA_opCap fits_sessOpAnsCap mkSessQueryCodeAll_opCap sessAdvSimHoles_of_redHolesRB_opCap
  sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8Default_chalAns_at
  sessAdvSimHoles_of_redHolesRB sessCw sessGateHooks sessGateHooks_sound sessOpWeight_le_of_gate)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  desFOK_of_constZero_desFOKN keep_regSt nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessClass_allGameQueries
  sessClass_queryBound)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compNodes_liftC_le
  nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimBridge

/-! ## §1. Tight `66`-Slope `SessG ℓ` Phase Codec (`leftTagTD65`, `sessPhaseCodec_natHoles_tight`) -/

section TightSessPhaseCodec

/-- Tight `66`-slope step/space budget of `nwP ++ ndesLeftTagCode ++ [load regX rR]` on list-free
`TagLay` chains (`NoListTag T = true`). -/
@[expose] def leftTagTD65 {S : Sig} {t : Ty S} (T : TagLay t) (w n : ℕ) : ℕ :=
  66 * n + tagConst65 T + 26 * TagLay.depth T + w + 17

/-- Closed `Phase.DesOK` for `leftTagPhaseDesCode` on any list-free `TagLay` chain (`66 * |bs|`). -/
theorem leftTagPhaseDesOK_tight {S : Sig} {w : ℕ} (hw : 0 < w) (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (T : TagLay t) (hT : TagW w T) (hnl : NoListTag T = true) (hdep : TagLay.depth T < 2 ^ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs) (o HB tBudget : ℕ)
    (In : List Bool → t.denote → Prop) (hIn : ∀ bs v, In bs v →
      bs = leftTagBits (TagLay.depth T) (T.idx v) ++ tagPay enc T v ∧
      TagOK enc T v ∧
      ValFitsW w enc t v ∧
      4 + leftTagTD65 T w bs.length ≤ tBudget)
    (hT3 : 3 ≤ tBudget) (hc : BlockAt p o (leftTagPhaseDesCode enc w hw T hT o)) :
    DesOK (spec := spec) w M enc p o (leftTagPhaseDesLen enc w hw T hT) HB tBudget t In := by
  have hpro : BlockAt p o desPrologue := hc.left
  have hrest : BlockAt p (o + 3) ([.const regQ 0] ++
      (nwP w regC regQ ++ (ndesLeftTagCode enc hw T hT (o + 4 + 8) ++ [.load regX rR]))) := by
    simpa [desPrologue] using hc.right
  have h0 : BlockAt p (o + 3) [.const regQ 0] := hrest.left
  have hD : BlockAt p (o + 4)
      (nwP w regC regQ ++ (ndesLeftTagCode enc hw T hT (o + 4 + 8) ++ [.load regX rR])) := by
    simpa [Nat.add_assoc] using hrest.right
  have hFOKN : DesFOKN (spec := spec) w M enc p (o + 4)
      (8 + ndesLeftTagLen enc hw T hT + 1) HB regC regQ regT regX (· = regSt) t
      (leftTagTD65 T w) In := by
    refine nw_desFOKN_bs (ndesLeftTagCode enc hw T hT) (ndesLeftTagLen enc hw T hT)
      (ndesLeftTagCode_length enc hw T hT) (qfree_ndesLeftTagCode enc hw T hT)
      (ntag w enc hw T hT).alloc
      (fun v => rdLeftTagTime (TagLay.depth T) (T.idx v) + (ntag w enc hw T hT).time v)
      hw M p (o + 4) HB regC regQ regT regX (· = regSt) (leftTagTD65 T w) In
      nwRegs_regC_regQ regX_ne_regHp keep_regSt (fun bs v hin hbD => ?_) hD
    obtain ⟨hbs, hl, hv, _⟩ := hIn bs v hin
    refine ⟨?_, ?_⟩
    · have hcost := ntag_cost_65 (enc := enc) hw T hT hnl v
      have hrt := rdLeftTagTime_le (TagLay.depth T) (T.idx v)
      have hpayLe : (tagPay enc T v).length ≤ bs.length := by rw [hbs, List.length_append]; omega
      have hmul : 65 * (tagPay enc T v).length ≤ 65 * bs.length := Nat.mul_le_mul_left 65 hpayLe
      unfold leftTagTD65
      omega
    · subst hbs
      exact ndesLeftTag_ok hw enc M p T hT hdep (o + 4 + 8) v hl hv hbD
  have hFOK := desFOK_of_constZero_desFOKN hw h0 hFOKN (by decide)
  have hDOK := DesFOK.toDesOK (tD := fun n => 1 + leftTagTD65 T w n)
    (T := tBudget - 3) hpro (fun bs v hin => hFOK bs v hin)
    rfl (fun bs v hin => by have := (hIn bs v hin).2.2.2; omega)
  simpa [leftTagPhaseDesLen, show 3 + (tBudget - 3) = tBudget by omega] using hDOK

theorem smQTagLay_noList (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] : NoListTag (smQTagLay ℓ Pt) = true := by
  dsimp only [smQTagLay, NoListTag]
  repeat rw [noListLay_sLayPt_eq]
  rfl

theorem smQTagLay_tagConst65_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    tagConst65 (smQTagLay ℓ Pt) ≤ 1000 := by
  dsimp only [smQTagLay, tagConst65]
  repeat rw [layConst65_sLayPt_eq _ _ rfl]
  simp only [sLayPtC65]
  omega

/-- Tight `66`-slope `Phase.DesOK` for `smQTPhaseDesCode` on `(SessG ℓ).Domain` queries. -/
theorem smQT_phaseDesOK_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : ℕ} (hw3 : 3 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs) (o HB tD : ℕ)
    (In : List Bool → (smQT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (hIn : ∀ bs v, In bs v → ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
        Fits w (bs.length + 4) ∧
        4 + leftTagTD65 (smQTagLay ℓ Pt) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD) (hc : BlockAt p o (smQTPhaseDesCode ℓ Pt w (by omega) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (smQTPhaseDesLen ℓ Pt w (by omega)) HB tD
      (smQT (ℓ := ℓ) (Pt := Pt)) In := by
  have hdep : TagLay.depth (smQTagLay ℓ Pt) < 2 ^ w := by
    rw [smQTagLay_depth]
    exact lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  refine leftTagPhaseDesOK_tight (by omega) (aEnc ℓ Pt) (smQTagLay ℓ Pt) (smQTagLay_tagW ℓ Pt w)
    (smQTagLay_noList ℓ Pt) hdep M p o HB tD In (fun bs v hin => ?_) hT3 hc
  obtain ⟨q, rfl, rfl, hf, htD⟩ := hIn bs v hin
  refine ⟨(smQ_bits_eq (Pt := Pt) q).symm, smQTagLay_tagOK hPt _, ?_, htD⟩
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _ (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono hf (smQenc_layEnc_len_le q))

/-- `outerSessTD n = 70 * n + 2 ^ 20` covers both `w + 72` and `4 + leftTagTD65 (smQTagLay ℓ Pt) w n`
across the entire `RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
theorem outerSessTD_covers {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    w + 72 ≤ outerSessTD n ∧ 4 + leftTagTD65 (smQTagLay ℓ Pt) w n ≤ outerSessTD n := by
  have hc := smQTagLay_tagConst65_le ℓ Pt
  have hd := smQTagLay_depth ℓ Pt
  dsimp only [outerSessTD, leftTagTD65]
  rw [hd]
  omega

/-- All 6 codec obligations of `SpkExtCode.NatCodecHolesRB` for `sessPhaseCodecCode` at
caller-chosen `(tD, tS)` (`w + 72 ≤ tD`, `4 + leftTagTD65 (smQTagLay ℓ Pt) w qCap ≤ tD`, `142 ≤ tS`). -/
theorem sessPhaseCodec_natHoles_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] {w : ℕ} (hw3 : 3 ≤ w) (M : RAMMacros)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (FB HB dst xI xS xF Δ qFuel qCap tD tS : ℕ) (htDb : w + 72 ≤ tD)
    (htDq : 4 + leftTagTD65 (smQTagLay ℓ Pt) w qCap ≤ tD) (htSb : 142 ≤ tS)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec I) T Unit Unit Bool Bool) (hwsIn : ws.cIn = nativeWire ())
    (_hwsAIn : ws.cAIn = nativeWire ()) (hwsAOut : ws.cAOut = nativeWire false)
    (hwsOut : ws.cOut = nativeWire false) (hwsGame : ws.game = gameOf (SessG ℓ))
    (hlI : (compileComp w E EC R.init [1] dst
      (1 + (sessPhaseCodecCode ℓ Pt w (by omega) FB tD tS).desLen .unit + 5)).length =
      compLen E EC R.init)
    (hlS : (compileComp w E EC R.handle [0, 1] dst ((sessPhaseCodecCode ℓ Pt w (by omega) FB tD tS).desLen
        (e2eSessionCodec ℓ Pt).Q + 5)).length =
      compLen E EC R.handle)
    (hlF : (compileComp w E EC R.finish [0, 1] dst
      ((sessPhaseCodecCode ℓ Pt w (by omega) FB tD tS).desLen .bool + 5)).length =
      compLen E EC R.finish)
    (hFB : FB + 1 < HB) (hHBq : 1 + wordsFor w qCap ≤ HB) (hfQ : Fits w (qCap + 4)) :
    let hw0 : 0 < w := by omega
    let cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    let Q_in : (SessG ℓ).Domain → Prop := fun q => (BitCodec.encode q).length ≤ qCap
    (∃ InD : List Bool → Unit → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init) 1 (cc.desLen .unit) HB cc.tD .unit InD ∧
      InD (ws.cIn.encode ()) () ∧ InOK w HB (ws.cIn.encode ())) ∧
    (∃ InD : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.step R.handle) 0 (cc.desLen (e2eSessionCodec ℓ Pt).Q)
        HB cc.tD (e2eSessionCodec ℓ Pt).Q InD ∧
      ∀ q, Q_in q → InD (ws.game.encQ q) ((e2eSessionCodec ℓ Pt).qenc q) ∧
        InOK w HB (ws.game.encQ q)) ∧
    (∃ InD : List Bool → Bool → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.fin R.finish) 0 (cc.desLen .bool) HB cc.tD .bool InD ∧
      ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)) ∧
    (∃ Out : List Bool → Unit → Prop, SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init)
        (1 + cc.desLen .unit + 5 + compLen E EC R.init + 7 + 2) (cc.serLen .unit) HB
        (Hmax HB Δ qFuel) cc.tS .unit (fun _ => True) (fun _ => True) Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r) ∧
    (∀ (q : (SessG ℓ).Domain), ∃ Out : List Bool → (e2eSessionCodec ℓ Pt).R.denote → Prop,
        SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt) (compilePhase w E EC rc.step R.handle)
          (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC R.handle + 7 + 2)
          (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ qFuel) cc.tS
          (e2eSessionCodec ℓ Pt).R (smRTFitsTS ℓ Pt tS q)
          (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
            (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
          Out ∧
        ∀ bs v, Out bs v → ws.game.decR q bs = (e2eSessionCodec ℓ Pt).rdec q v) ∧
    (∃ (P_out : Bool → Prop) (Out : List Bool → Bool → Prop), (∀ v, P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt) (compilePhase w E EC rc.fin R.finish)
        (cc.desLen .bool + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen .bool) HB
        (Hmax HB Δ qFuel) cc.tS .bool P_out (fun _ => True) Out ∧
      ∀ bs v, Out bs v → ws.cOut.decodeOut bs = v) := by
  dsimp only
  set hw0 : 0 < w := by omega
  set cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
  set rc := nativeRC E EC R cc FB HB dst xI xS xF
  have hwf0 : wordsFor w 0 = 0 := by
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  have hwf1 : wordsFor w 1 = 1 := by
    simp [wordsFor, show w ≠ 0 by omega, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun bs v => bs = [] ∧ v = (), unitPhaseDesOK hw0 hPt M _ 1 HB tD (by omega)
        (blockAt_initN_des w E EC R cc FB HB dst xI xS xF),
      ⟨by rw [hwsIn]; rfl, rfl⟩, ?_⟩
    rw [hwsIn]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    show (packBits w []).length + 1 ≤ HB
    rw [packBits_length hw0]; simp [hwf0]; omega
  · refine ⟨fun bs v => ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
        (BitCodec.encode q).length ≤ qCap,
      smQT_phaseDesOK_tight hw3 hPt M _ 0 HB tD
        (fun bs v => ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
          (BitCodec.encode q).length ≤ qCap)
        (fun bs v ⟨q, hbs, hv, hle⟩ => ⟨q, hbs, hv,
          fits_mono (show bs.length + 4 ≤ qCap + 4 by rw [hbs]; omega) hfQ, by
            have hmono : leftTagTD65 (smQTagLay ℓ Pt) w bs.length ≤
                leftTagTD65 (smQTagLay ℓ Pt) w qCap := by
              unfold leftTagTD65
              rw [hbs]
              omega
            omega⟩)
        (by omega) (blockAt_stepN_des w E EC R cc FB HB dst xI xS xF),
      fun q hq => ⟨⟨q, by rw [hwsGame]; rfl, rfl, hq⟩, ?_⟩⟩
    rw [hwsGame]
    have hle : wordsFor w (BitCodec.encode q).length ≤ wordsFor w qCap := by
      unfold wordsFor
      simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)
    refine ⟨fits_mono (show (BitCodec.encode q).length ≤ qCap + 4 by omega) hfQ, ?_⟩
    show (packBits w (BitCodec.encode q)).length + 1 ≤ HB
    rw [packBits_length hw0]; omega
  · refine ⟨fun bs b => bs = [b], boolPhaseDesOK hw0 hPt M _ 0 HB tD htDb
        (blockAt_finN_des w E EC R cc FB HB dst xI xS xF),
      fun b => ⟨by rw [hwsAOut]; rfl, ?_⟩⟩
    rw [hwsAOut]
    refine ⟨Nat.one_lt_two_pow (by omega), ?_⟩
    show (packBits w [b]).length + 1 ≤ HB
    rw [packBits_length hw0, List.length_singleton, hwf1]; omega
  · refine ⟨fun bs _ => bs = [], unitPhaseSerNatOKP hw0 (by show 20 ≤ tS; omega)
        (blockAt_initN_ser w E EC R cc FB HB dst xI xS xF hlI),
      fun _ _ _ => rfl⟩
  · intro q
    refine ⟨fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v),
      smRT_serNatOKP hw3 FB _ HB (Hmax HB Δ qFuel) tS hFB q (blockAt_stepN_ser w E EC R cc FB HB dst xI xS xF hlS),
      fun bs v hbs => by rw [hbs, hwsGame]; exact smRT_decR q v⟩
  · refine ⟨fun _ => True, fun bs b => bs = [b], fun _ => trivial, boolPhaseSerNatOKP hw0 htSb
        (blockAt_finN_ser w E EC R cc FB HB dst xI xS xF hlF),
      fun bs b hbs => by
        rw [hbs, hwsOut]
        exact (nativeWire_decodeOut_encode lawfulBitCodec_bool false b).1⟩

end TightSessPhaseCodec

/-! ## §2. Unconditional `1600`-Factor `sessSpqrExtCode` Kit at `atomicSpqrStateSplitTbl` -/

section SpqrSplitKit1600

private theorem withInlineE_orElse_local {S : Sig} {O : Ops S} (E : ExtCode O) (t₁ t₂ : InlineTbl O) :
    withInlineE E (t₁.orElse t₂) = withInlineE (withInlineE E t₂) t₁ := by
  cases E
  dsimp only [withInlineE, InlineTbl.orElse]
  congr 1 <;> (funext o; cases t₁ o <;> rfl)

private theorem extR_mono_local {S : Sig} {O : Ops S} {C₁ C₂ : ℕ} {E : ExtCode O}
    (h : ExtR C₁ E) (hle : C₁ ≤ C₂) : ExtR C₂ E where
  findB K ra rb := (h.findB K ra rb).trans (by omega)
  anyB K ra rb := (h.anyB K ra rb).trans (by omega)
  mapB K ra rb := (h.mapB K ra rb).trans (by omega)
  foldrB K ra rb rc := (h.foldrB K ra rb rc).trans (by omega)
  op o ra := (h.op o ra).trans (by omega)

/-- **Unconditional `OpTableOKSize` (`1600` factor) on `(fun _ => True)`** for
`sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` (`64 ≤ w`). -/
theorem sessSpqrExtCode_opTableOKSize_1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : OpTableOKSize
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)).opX
      (fun _ => True) 1600 1600
      (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w) := by
  have hBase : OpTableOKSize (loopBase (atomicPureOps ℓ Pt)).opX (fun _ => True) 1600 1600
      (compSz ℓ Pt w) := fun _ _ _ => Nat.zero_le _
  have hSplitBnd := atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (N := w) le_rfl (compSz ℓ Pt w) (fun _ => le_rfl)
  have hExtra := withInlineE_opTableOKSize (loopBase (atomicPureOps ℓ Pt))
    (atomicSpqrStateSplitTbl ℓ Pt w) hBase hSplitBnd
  have hExtraAll : OpTableOKSize (withInlineE (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w)).opX
      (fun _ => True) 1600 1600 (compSz ℓ Pt w) :=
    fun o _ x => hExtra o (Or.inr trivial) x
  have hMFBnd := (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
    (fun o v => by
      show 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v ≤
        1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v
      omega)
    le_rfl le_rfl (fun _ => le_rfl)
  have hMF := withInlineE_opTableOKSize
    (withInlineE (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w))
    (compMFTbl ℓ Pt w) hExtraAll hMFBnd
  have hPure : OpTableOKSize (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))).opX
      (fun _ => True) 1600 1600 (compSz ℓ Pt w) := by
    intro o _ x
    change (withInlineE (loopBase (atomicPureOps ℓ Pt))
        ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))).opX o x ≤ _
    rw [withInlineE_orElse_local]
    exact hMF o (Or.inr trivial) x
  rintro ((((o₁ | _) | _) | _) | _) _ x
  · exact hPure o₁ trivial x
  all_goals exact Nat.zero_le _

/-- **Unconditional `ExtR 7`** for `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` (`64 ≤ w`). -/
theorem sessSpqrExtCode_extR_split {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw64 : 64 ≤ w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ExtR 7 (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) := by
  have hSplitBnd := atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (N := w) le_rfl (compSz ℓ Pt w) (fun _ => le_rfl)
  have hExtra : ExtR 7 (withInlineE (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    withInlineE_extR _ _ (loopBase_extR' ℓ Pt) hSplitBnd le_rfl
  have hMF : ExtR 7 (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))) := by
    change ExtR 7 (withInlineE (loopBase (atomicPureOps ℓ Pt))
      ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w)))
    rw [withInlineE_orElse_local]
    exact withInlineE_extR _ _ hExtra (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl) le_rfl
  exact sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR hMF)))

/-- **Concrete `AtomicT1.DynKit` (`1600` factor)** for
`sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` (`64 ≤ w ≤ 192`). -/
@[expose] noncomputable def sessSpqrDynKit1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : DynKit w M (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) :=
  DynKit.ofSize
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by omega)) hfin
    (sessSpqrExtCode_opTableOKSize_1600 hw64 C K Dh encPt encT decT lam) (fun _ _ => 6) (fun g x => qc.XQ g x + 6)
    (fun _ _ => True) (fun e ρ _ => exprCalls_true e ρ) (fun s' _ e ρ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      change (atomicSampCodeR w hw0 rfl).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl).XS
            s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun g _ _ _ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      exact le_rfl)

/-- Static per-operator fuel charge `2 * sessCw` (`2 * 1377 = 2754 ≥ 1600`) covering
`sessSpqrDynKit1600`. -/
@[expose] def sessCw1600 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (L G Nb K : ℕ)
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op) : ℕ :=
  2 * sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K o

/-- Lifted re-sampled `atomicSessionOps` computation matching `(reSampR f (liftSessBaseRed … R)).*`
by `rfl`. -/
@[expose] def liftSessReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c))

@[expose] def liftSessReE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  liftSessReC C K Dh encPt encT decT lam I hw0 (.ret e)

theorem liftSessReC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ a)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) b) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c k) =
      .bind (liftSessReC C K Dh encPt encT decT lam I hw0 c)
        (liftSessReC C K Dh encPt encT decT lam I hw0 k) := rfl

private theorem opQ_map_inl_nodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O₁.Op} :
    ∀ (opt : Option (Computational.Proofs.ReductionDsl.OpQuery.OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inl o)
          io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inl o)
          io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => Computational.Proofs.WordRAM.Session.SpkSessQuery.exprNodes_inlOps _

private theorem opQ_map_inr_nodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O₂.Op} :
    ∀ (opt : Option (Computational.Proofs.ReductionDsl.OpQuery.OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inr o)
          io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inr o)
          io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => Computational.Proofs.WordRAM.Session.SpkSessQuery.exprNodes_inrOps _

private theorem opQTbl_sum_post_exprNodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (t₁ : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O₁ T')
    (t₂ : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) : ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inl_nodes_local (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inr_nodes_local (t₂ o) ho h).le.trans (h₂ o ho)

private theorem sessTbl_post_exprNodes_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes_local _ _
    (opQTbl_sum_post_exprNodes_local _ _ (opQTbl_sum_post_exprNodes_local _ _ (opQTbl_sum_post_exprNodes_local _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes_local _ _
            (fun o _ => by
              cases o
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl, Option.get, exprNodes]
              omega)
            (fun _ _ => by
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.get, exprNodes]
              omega)))
        (fun _ _ => by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]
          omega))
      (opQTbl_sum_post_exprNodes_local _ _
        (fun o _ => by
          cases o
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl, Option.get, exprNodes]
          omega)
        (fun o _ => by
          cases o <;>
            (dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, Option.get, exprNodes]; omega))))
    (fun _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]
      omega)

private theorem compNodes_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    compNodes (I := withBaseSmp J) (dropSamplePtC c h) = compNodes (I := withAtomicSmp J) c := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [dropSamplePtC, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      simp only [dropSamplePtC, compNodes, ih h]

private theorem compNodes_reSampC_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compNodes (reSampC f c) = compNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [reSampC, compNodes, compNodes_reSampC_local f c, compNodes_reSampC_local f k]
  | _, _, .ite _ c d => by
      simp only [reSampC, compNodes, compNodes_reSampC_local f c, compNodes_reSampC_local f d]
  | _, _, .caseOpt _ n s => by
      simp only [reSampC, compNodes, compNodes_reSampC_local f n, compNodes_reSampC_local f s]
  | _, _, .caseSum _ l r => by
      simp only [reSampC, compNodes, compNodes_reSampC_local f l, compNodes_reSampC_local f r]
  | _, _, .iter _ _ b => by simp only [reSampC, compNodes, compNodes_reSampC_local f b]
  | _, _, .findM _ _ p => by simp only [reSampC, compNodes, compNodes_reSampC_local f p]
  | _, _, .anyM _ _ p => by simp only [reSampC, compNodes, compNodes_reSampC_local f p]
  | _, _, .mapM _ _ g => by simp only [reSampC, compNodes, compNodes_reSampC_local f g]
  | _, _, .consumeFirstM _ _ p _ => by simp only [reSampC, compNodes, compNodes_reSampC_local f p]
  | _, _, .foldM _ _ _ g => by simp only [reSampC, compNodes, compNodes_reSampC_local f g]

/-- **`compReq ≤ 1024 * cm.size`** for `liftSessReC` compiled with
`sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` and any `QueryR 32` `QueryCode` (`32 * 32 = 1024`). -/
theorem sessSpqr_liftSessReC_compReq_le_size {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) (sessBaseExtCodeC w (by omega) qc))
      (liftSessReC C K Dh encPt encT decT lam I (by omega) cm) ≤ 1024 * cm.size := by
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  have h1 := compReq_le_nodes (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
    (reSampEC f (sessBaseExtCodeC w hw0 qc)) (by decide : 4 ≤ 32)
    (extR_mono_local (sessSpqrExtCode_extR_split hw64 C K Dh encPt encT decT lam) (by decide))
    (sessBaseExtCodeC_extRC hw0 (by decide) qc hqc) (liftSessReC C K Dh encPt encT decT lam I hw0 cm)
  have hre := compNodes_reSampC_local f
    (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) cm))
  have hd := compNodes_dropSamplePtC_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
    (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) cm)
  have h2 := compNodes_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    (sessTbl_post_exprNodes_local (ℓ := ℓ) (Pt := Pt) _ C K Dh encPt encT decT lam) cm
  have h3 := compNodes_le_size cm
  dsimp only [liftSessReC, f] at h1 hre
  rw [hre, hd] at h1
  exact h1.trans ((Nat.mul_le_mul_left 32 h2).trans (by omega))

/-- Static `.cost` amplification across `reSampR f (liftSessBaseRed … R)` (`≤ 20 * R.*.cost`). -/
theorem liftSessReC_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    (liftSessReC C K Dh encPt encT decT lam I hw0 cm).cost ≤ 20 * cm.cost := by
  have hPostLe : PostLe (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
      rw [← postC_get h]
      exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o
    omega
  dsimp only [liftSessReC]
  rw [cost_reSampC]
  exact (dropSamplePtC_cost (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
    (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) cm)).le.trans
    (liftC_cost_le atomicSessionOps_cost_pos hPostLe cm)

end SpqrSplitKit1600

/-! ## §3. All-32-Tag `XQ + 6` Bounds (`mkSessQueryCodeAll_cap`, `f8SessQueryCodeAll_tight`, `dfSessQueryCodeAll_tight`) -/

section AllTagQueryWeights

/-- Per-tag challenger weight for `f8ChalQC_tight35` (`68 * capTag g₀` on `.tr | .ch | .dl | .ij`
and `9000 * capTag .cr` on `.cr` at `w ≤ 192`). -/
@[expose] def f8TightChalWeight (w : ℕ) (capTag : SMTag → ℕ) : SMTag → ℕ
  | .cr => 9000 * capTag .cr + w + 60000
  | g₀ => 68 * capTag g₀ + w + 6000

private theorem flatTimeConst_le_upper_local {S : Sig} : ∀ (t : Ty S) (π : List Bool),
      Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have hnav := navCode_length_le π
      simp only [Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst, flatTimeUpper]
      omega
  | .opt t, π => by
      have hnav := navCode_length_le π
      have h2 := flatTimeConst_le_upper_local t (π ++ [false])
      simp only [Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst, flatTimeUpper,
        List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := flatTimeConst_le_upper_local t (π ++ [false])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst, flatTimeUpper,
        List.length_append, List.length_singleton] at h1 h2 ⊢
      omega
  | .sum t u, π => by
      have hnav := navCode_length_le π
      have h1 := flatTimeConst_le_upper_local t (π ++ [true])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst, flatTimeUpper,
        List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

private theorem f8ChalQC_tight_XQ_le_ne_cr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (capTag : SMTag → ℕ) (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (hC65 : sLayPtC65 ((fig8SmIface ℓ Pt).cod g₀) ≤ 2000) (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (hSer : (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
      48 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + 1000) :
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
    2 * (5 + S0.time x + 5) + Lx + 4 +
      ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w (capTag g₀) + 12 + 6 ≤
      97 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        f8TightChalWeight w capTag g₀ := by
  intro S0 hnt Lx
  have ha := fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne
  let L := sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt
  have hL65 : layConst65 L ≤ 2000 := by
    dsimp only [L]
    rw [layConst65_sLayPt_eq _ _ ha]
    exact hC65
  have hwgt : f8TightChalWeight w capTag g₀ = 68 * capTag g₀ + w + 6000 := by
    cases g₀ <;> first | rfl | exact absurd rfl hne
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD65 L w (capTag g₀) + 12 + 6 ≤ _
  dsimp only [S0, Lx, ndesTD65]
  rw [hwgt]
  omega

/-- Tight `XQ + 6` bound across all 5 tags of `f8ChalQC_tight35`. -/
theorem f8ChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTag → ℕ) (g₀ : SMTag) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        f8TightChalWeight w capTag g₀ := by
  let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have hSer : S0.time x ≤ 48 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fig8SmChalPrefix g₀) ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀) x
    have hc : Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst
        ((fig8SmIface ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper_local ((fig8SmIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmChalPrefix g₀)
      ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmChalPrefix g₀)
      ((fig8SmIface ℓ Pt).dom g₀) (fig8SmDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  cases g₀ with
  | tr =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .tr (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | ch =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .ch (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | dl =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .dl (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | ij =>
      exact f8ChalQC_tight_XQ_le_ne_cr capTag .ij (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | cr =>
      have hqCr : (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by
        cases x <;> rfl
      have hK : sLayPtK (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) ≤ 3000 := by simp only [sLayPtK]; omega
      let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .cr
      let Lcr := sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      have hlayK : layK Lcr ≤ 3000 := by
        dsimp only [Lcr]
        rw [layK_sLayPt_eq _ _ fig8CrRawT_adm]
        exact hK
      have hndes : ndesTD Lcr w Lx ≤ 3001 * Lx + 3001 + w + 16 := by
        dsimp only [ndesTD]
        have hm : (layK Lcr + 1) * (Lx + 1) ≤ 3001 * (Lx + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hbP : bPost w = 35 := by unfold bPost; simp [hw192]
      have hcost := crPostExpr_cost_le (ℓ := ℓ) (Pt := Pt) (capTag .cr)
      have hpost : bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost ≤
          5600 * capTag .cr + 7000 := by
        rw [hbP]
        have hm := Nat.mul_le_mul_left 35 hcost
        omega
      change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD Lcr w Lx + 12 +
        bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost + 6 + 6 ≤
        97 * (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length +
        (9000 * capTag .cr + w + 60000)
      dsimp only [Lx] at hndes ⊢
      omega

/-- Wire-length slope for `mkSessQueryCodeAll_cap`: `4097` on `.spqr .spqrChainAddEpoch` and `97`
on every other tag. -/
@[expose] def sessAllQuerySlope {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ
  | .inl ⟨.inr .spqrChainAddEpoch, _⟩ => 4097
  | _ => 97

/-- All-32-primitive-tag `XQ + 6` bound for `mkSessQueryCodeAll_cap`:
* `97 * |encode q| + (3002 * cap + w + 8000)` on all 31 flat primitive/sampler tags;
* `4097 * |encode q| + (3002 * cap + w + 40000)` on `.spqr .spqrChainAddEpoch`. -/
theorem mkSessQueryCodeAll_cap_prim_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (hprim : ∀ g₀, g ≠ .inr (.inr g₀))
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeAll_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap chalQC).XQ g x + 6 ≤
      sessAllQuerySlope g *
        (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * cap + w + 40000) := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | sp, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc)
      x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc)
      x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc)
      x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc)
      x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc)
      x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc)
      x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · by_cases hsp : sp = .spqrChainAddEpoch
    · subst hsp
      let gAdd : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag := .inl ⟨.inr .spqrChainAddEpoch, h⟩
      let S0 := spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
      have ha := spqrCod_adm (ℓ := ℓ) (Pt := Pt) .spqrChainAddEpoch
      have hbits : S0.bits x = BitCodec.encode
            ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ gAdd x) :=
        spqrChainAddEpochDomSer_bits_add (ℓ := ℓ) (Pt := Pt) W w regQ_ge13 x
      have ht0 := spqrChainAddEpochDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
      change S0.time x ≤ 2048 * (S0.bits x).length + 16384 at ht0
      rw [hbits] at ht0
      set qlen := (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ gAdd x)).length
      let L := sLayPt ℓ Pt ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod gAdd) (adm_noTbl _ ha)
      have hK : sLayPtK (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch) ≤ 3000 := by
        simp only [sLayPtK]; omega
      have hlayK : layK L ≤ 3000 := by
        change layK (sLayPt ℓ Pt (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch)
          (adm_noTbl _ ha)) ≤ 3000
        rw [layK_sLayPt_eq _ _ ha]
        exact hK
      have hndes : ndesTD L w cap ≤ 3001 * cap + 3001 + w + 16 := by
        dsimp only [ndesTD]
        have hm : (layK L + 1) * (cap + 1) ≤ 3001 * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hEqX : (mkSessQueryCodeAll_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC).XQ gAdd x =
          2 * (5 + S0.time x + 5) + (qlen + cap) + 4 + ndesTD L w cap + 12 := by
        have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
        dsimp only [mkSessQueryCodeAll_cap, gAdd]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
        rfl
      change (mkSessQueryCodeAll_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC).XQ gAdd x + 6 ≤
        4097 * qlen + (3002 * cap + w + 40000)
      rw [hEqX]
      omega
    · have hf : spqrOpFlat sp = true := by
        cases sp <;> first | exact absurd rfl hsp | rfl
      have hSlope : sessAllQuerySlope (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I) (.inl ⟨.inr sp, h⟩) = 97 := by
        cases sp <;> first | exact absurd rfl hsp | rfl
      have hSame : (mkSessQueryCodeAll_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC).XQ (.inl ⟨.inr sp, h⟩) x =
          (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.mkSessQueryCodeOfChal_cap
            (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) hI w hw0 cap chalQC).XQ (.inl ⟨.inr sp, h⟩) x := by
        dsimp only [mkSessQueryCodeAll_cap,
          Computational.Proofs.WordRAM.Session.Fig8TightCodecs.mkSessQueryCodeOfChal_cap]
        simp only [hf, ↓reduceDIte]
      rw [hSame, hSlope]
      exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _ (fun _ hc => by cases hc) x).trans (by omega)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact (mkSessQueryCodeOfChal_cap_prim_XQ_le hI hw0 chalQC _
        (fun _ hc => by rcases hc with ⟨⟨⟩⟩) x).trans (by dsimp only [sessAllQuerySlope]; omega)
  · exact (hprim g₀ rfl).elim

/-- Per-`SessOp` `XQ + 6` bound for `mkSessQueryCodeAll_opCap` (all 32 primitive/sampler tags). -/
theorem mkSessQueryCodeAll_opCap_prim_XQ_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (capOp : SessionPrim.SessOp → ℕ) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (o : SessionPrim.SessOp) (ho : sessOpOfBaseTag g = some o)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 capOp chalQC).XQ g x + 6 ≤
      sessAllQuerySlope g *
        (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * capOp o + w + 40000) := by
  have hne : ∀ g₀, g ≠ .inr (.inr g₀) := by
    intro g₀ hg; subst hg; cases ho
  dsimp only [mkSessQueryCodeAll_opCap]
  rw [ho]
  exact mkSessQueryCodeAll_cap_prim_XQ_le (cap := capOp o) hI hw0 chalQC g hne x

end AllTagQueryWeights

/-! ## §4. Shared `OuterSimPkg` & `outerSimPkg_to_sessAdvSimHoles` (`simFig8` + `simDeliverForge`) -/

section OuterSimBridge

/-- Wire-length predicate on `(SessG ℓ).Domain` queries enforced by `(sessionClassesAbs …).sess`. -/
@[expose] def Q_sess (ℓ n : ℕ) (t : (SessG ℓ).Domain) : Prop := (BitCodec.encode t).length ≤ n

/-- Quadratic + linear word-width headroom tailored to `outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ +
2 ^ 42 * (q + 2)`: extracts `65 * (2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1))`
directly from `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n` (`64 ≤ w`). -/
theorem sessionRAMTimeMax_fits_outerSess {ℓ w n qep q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : Fits w
      (Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
        outerSessTS ℓ) := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 97000000 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN
    rw [hJumps]
    have h1 : 97000000 ≤ 2 ^ 12 * (25000 + (Nat.log 2 (qep + 1) + 1)) := by omega
    have h2 := Nat.mul_le_mul_left ((q + 3) ^ 2) h1
    nlinarith
  have hTimeGe : 65536 * 97000000 * (q + 3) ^ 2 + 1024 * (q + 3) * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
    nlinarith
  have hw65 : 65 ≤ w + 1 := by omega
  have hmul : 65 * (2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1)) ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    have hbase : 2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1) ≤
        2 * sessionRAMTimeMax ℓ qep q n + n + 1 := by nlinarith
    have hm := Nat.mul_le_mul hbase hw65
    nlinarith
  have hHmax : Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ ≤ 65 * (2 * 65536 * 97000000 * (q + 3) ^ 2 + 2048 * (q + 3) * (n + 1)) := by
    dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8, outerSessTD, outerSessXS, outerSessTS]
    nlinarith
  exact lt_of_le_of_lt (hHmax.trans hmul) hp

/-- Every `(SessG ℓ).Domain` query `t` with `(BitCodec.encode t).length ≤ n` has
`ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t)`. -/
theorem valFitsW_smQenc {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (t : (SessG ℓ).Domain) (ht : Q_sess ℓ n t) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) := by
  have hfAll := sessionRAMTimeMax_fits_outerSess hw64 hℓ hW
  have hn4 : (BitCodec.encode t).length + 4 ≤
      Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
        outerSessTS ℓ := by
    dsimp only [Q_sess] at ht
    dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8]
    omega
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _ (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono (fits_mono hn4 hfAll) (smQenc_layEnc_len_le t))

/-- **Shared run-local simulation package (`OuterSimPkg`) for `SessG ℓ` reductions** (`simFig8` and
`simDeliverForge`) compiled with `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` and
`sessPhaseCodecCode`. -/
structure OuterSimPkg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (xI xS xF tS : ℕ)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool) where
  Reach : ℕ → R.σ.denote → Prop
  qinVal : ∀ t, Q_sess ℓ n t →
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t)
  sizeBound : R.size ≤ 2 ^ 25
  costBound : R.init.cost ≤ 2 ^ 28 * (q + 2) ∧
    R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
    R.finish.cost ≤ 2 ^ 28 * (q + 2)
  reachVal : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s
  reachInit :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons () .nil)), Reach q v.2
  reachStep :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k s, k < q → Reach (k + 1) s → ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach k v.2
  fitsInit :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons () .nil)
  fitsStep :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k t s, k < q → Q_sess ℓ n t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k s (b : Bool), k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))
  xInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ X, CompXB Ans E_spqr EC_re R_re.init X ∧ X (.cons () .nil) ≤ xI
  xStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ X, CompXB Ans E_spqr EC_re R_re.handle X ∧
      ∀ k t s, k < q → Q_sess ℓ n t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
        ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) →
        X (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ xS
  xFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ X, CompXB Ans E_spqr EC_re R_re.finish X ∧
      ∀ k s (b : Bool), k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s → X (.cons s (.cons b .nil)) ≤ xF
  outFitsTS :
    let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∀ k t s, k < q → Q_sess ℓ n t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt tS t v.1

/-- **Master `SessOK → OuterSimPkg` constructor**: builds `OuterSimPkg` directly from static
`size`/`cost` bounds and `SessOK` certificates on `liftSessReC … R.init`, `R.handle`, and `R.finish`
at `(sessSpqrDynKit1600 …).W`. -/
noncomputable def OuterSimPkg.of_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q xI xS xF tS : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hSize : R.size ≤ 2 ^ 25) (hCost : R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R.finish.cost ≤ 2 ^ 28 * (q + 2))
    (Reach : ℕ → R.σ.denote → Prop) (hQinVal : ∀ t, Q_sess ℓ n t →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W (fun _ => True)
      (liftSessReC C K Dh encPt encT decT lam I (by omega) R.init)
      (fun _ v => Reach q v.2) xI)
    (hHandle : ∀ k < q, ∀ t, Q_sess ℓ n t →
      SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc t)
        (liftSessReC C K Dh encPt encT decT lam I (by omega) R.handle)
        (fun _ v => Reach k v.2 ∧ smRTFitsTS ℓ Pt tS t v.1) xS)
    (hFin : ∀ k ≤ q, SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftSessReC C K Dh encPt encT decT lam I (by omega) R.finish)
        (fun _ _ => True) xF) :
    OuterSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc xI xS xF tS R :=
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
  let kit := sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc
  { Reach := Reach
    qinVal := hQinVal
    sizeBound := hSize
    costBound := hCost
    reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs => (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit :=
      let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_true Ans R_re.init _)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep :=
      let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_true Ans R_re.handle _)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin :=
      let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_true Ans R_re.finish _)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outFitsTS := fun k t s hk ht hR hs hq v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv).2 }

/-- Upper bound `smRTFlatConst ℓ Pt ≤ 1000` (independent of `ℓ` and `Pt`). -/
theorem smRTFlatConst_le_1000 (ℓ : ℕ) (Pt : Type) : smRTFlatConst ℓ Pt ≤ 1000 := by
  have h0 := flatTimeConst_le_upper_local (S := atomicSig ℓ Pt) (.opt (ReductionDsl.B 32)) []
  have h1 := flatTimeConst_le_upper_local (S := atomicSig ℓ Pt) (.opt ReductionDsl.recvResultT) []
  have h2 := flatTimeConst_le_upper_local (S := atomicSig ℓ Pt) (.opt ReductionDsl.GhostStT) []
  simp only [flatTimeUpper, List.length_nil] at h0 h1 h2
  dsimp only [smRTFlatConst]
  omega

/-- `(none, (none, none))` satisfies `smRTFitsTS ℓ Pt tS t` whenever `2500 ≤ tS`. -/
theorem smRTFitsTS_all_none {ℓ tS : ℕ} {Pt : Type} (htS : 2500 ≤ tS) (t : (SessG ℓ).Domain) :
    smRTFitsTS ℓ Pt tS t (none, (none, none)) := by
  have hfc := smRTFlatConst_le_1000 ℓ Pt
  have hlen : ((OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t
        ((none, (none, none)) : (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt)
          ReductionDsl.GhostStT).denote))).length = 1 := by
    rcases t with ((((_ | _) | _) | _) | _) <;> rfl
  dsimp only [smRTFitsTS]
  rw [hlen]
  omega

/-- Closed `OuterSimPkg` for `dummyBoolSessionRed (withAtomicSmp I) .unit` (`¬ ℓ < 10 ^ 6` fallback). -/
noncomputable def dummyBoolSessionRed_outerSimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (n q xI xS xF tS : ℕ) (htS : 2500 ≤ tS)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hQinVal : ∀ t, Q_sess ℓ n t →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t)) :
    OuterSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc xI xS xF tS
      (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) .unit) :=
  OuterSimPkg.of_sessOK hw64 hw192 hfin qc
    (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) .unit)
    (by simp [dummyBoolSessionRed, CostedReduction.size, Comp.size, Expr.size])
    ⟨by simp [dummyBoolSessionRed, Comp.cost, Expr.cost]; omega,
     by simp [dummyBoolSessionRed, Comp.cost, Expr.cost]; omega,
     by simp [dummyBoolSessionRed, Comp.cost, Expr.cost]; omega⟩
    (fun _ _ => True) hQinVal (fun _ _ _ _ => trivial)
    (SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _))
    (fun _ _ t _ =>
      SessOK.ret Ans _ (fun _ _ _ => ⟨⟨trivial, trivial, trivial⟩, trivial⟩)
        (fun _ _ _ => ⟨trivial, smRTFitsTS_all_none htS t⟩)
        (fun _ _ _ => Nat.zero_le _))
    (fun _ _ =>
      SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => Nat.zero_le _))

private theorem le_of_add_eq {a b c : ℕ} (h : a + b = c) : a ≤ c := h ▸ Nat.le_add_right a b

private theorem sz_init_le {a b c : ℕ} (h : a + b + c ≤ 2 ^ 25) : a ≤ 2 ^ 25 :=
  (Nat.le_add_right a b).trans ((Nat.le_add_right (a + b) c).trans h)

private theorem sz_handle_le {a b c : ℕ} (h : a + b + c ≤ 2 ^ 25) : b ≤ 2 ^ 25 :=
  (Nat.le_add_left b a).trans ((Nat.le_add_right (a + b) c).trans h)

private theorem sz_finish_le {a b c : ℕ} (h : a + b + c ≤ 2 ^ 25) : c ≤ 2 ^ 25 :=
  (Nat.le_add_left c (a + b)).trans h

private theorem lay_room_le (fb req sz : ℕ) (hReq : req ≤ 1024 * sz) (hSz : sz ≤ 2 ^ 25) :
    fb + 4 + req ≤ fb + 2 ^ 36 := by
  have h1 : req ≤ 1024 * 2 ^ 25 := hReq.trans (Nat.mul_le_mul_left 1024 hSz)
  have h2 : 4 + req ≤ 2 ^ 36 := (Nat.add_le_add_left h1 4).trans (by norm_num)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h2 fb

private theorem delta_init_le (td c c0 ℓ n q : ℕ) (hc : c ≤ 20 * c0) (hc0 : c0 ≤ 2 ^ 28 * (q + 2)) :
    td + (35 * c + outerSessXI ℓ) ≤ td + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q := by
  dsimp only [outerSessXI, outerSessXS]
  have h1 : 35 * c ≤ 35 * (20 * (2 ^ 28 * (q + 2))) :=
    Nat.mul_le_mul_left 35 (hc.trans (Nat.mul_le_mul_left 20 hc0))
  have h2 : 35 * (20 * (2 ^ 28 * (q + 2))) + 2 ^ 36 ≤ 2 ^ 40 * (q + 2) + 2 ^ 42 * (q + 2) :=
    le_of_add_eq (b := 5309653319680 * q + 10550587162624) (by ring)
  have h3 : (35 * c + (2 ^ 20 * ℓ + 2 ^ 36)) ≤ 2 ^ 40 * (q + 2) + (940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)) := by
    calc 35 * c + (2 ^ 20 * ℓ + 2 ^ 36)
        ≤ 35 * (20 * (2 ^ 28 * (q + 2))) + (2 ^ 20 * ℓ + 2 ^ 36) := Nat.add_le_add_right h1 _
      _ = (35 * (20 * (2 ^ 28 * (q + 2))) + 2 ^ 36) + 2 ^ 20 * ℓ := by ring
      _ ≤ (2 ^ 40 * (q + 2) + 2 ^ 42 * (q + 2)) + 2 ^ 20 * ℓ := Nat.add_le_add_right h2 _
      _ ≤ (2 ^ 40 * (q + 2) + 2 ^ 42 * (q + 2)) + 2 ^ 20 * ℓ + 940 * n := Nat.le_add_right _ _
      _ = 2 ^ 40 * (q + 2) + (940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)) := by ring
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h3 td

private theorem delta_step_le (td c c0 xs q : ℕ) (hc : c ≤ 20 * c0) (hc0 : c0 ≤ 2 ^ 28 * (q + 2)) :
    td + (35 * c + xs) ≤ td + 2 ^ 40 * (q + 2) + xs := by
  have h1 : 35 * c ≤ 2 ^ 40 * (q + 2) :=
    (Nat.mul_le_mul_left 35 (hc.trans (Nat.mul_le_mul_left 20 hc0))).trans
      (le_of_add_eq (b := 911606808576 * (q + 2)) (by ring))
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right h1 xs) td

private theorem delta_fin_le (td c c0 ℓ n q : ℕ) (hc : c ≤ 20 * c0) (hc0 : c0 ≤ 2 ^ 28 * (q + 2)) :
    td + (35 * c + outerSessXF) ≤ td + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q := by
  dsimp only [outerSessXF, outerSessXS]
  have h1 : 35 * c ≤ 35 * (20 * (2 ^ 28 * (q + 2))) :=
    Nat.mul_le_mul_left 35 (hc.trans (Nat.mul_le_mul_left 20 hc0))
  have h2 : 35 * (20 * (2 ^ 28 * (q + 2))) + 2 ^ 25 ≤ 2 ^ 40 * (q + 2) :=
    le_of_add_eq (b := 911606808576 * q + 1823180062720) (by ring)
  have h3 : 35 * c + 2 ^ 25 ≤ 2 ^ 40 * (q + 2) + (940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)) :=
    ((Nat.add_le_add_right h1 _).trans h2).trans (Nat.le_add_right _ _)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h3 td

private theorem hHBq_arith (ℓ w n : ℕ) (hw0 : 0 < w) (hw192 : w ≤ 192) : 1 + wordsFor w n ≤ outerHB ℓ n := by
  have hwf : wordsFor w n ≤ n + w := by
    unfold wordsFor
    simp only [hw0.ne', ↓reduceIte]
    exact (Nat.div_le_self (n + w - 1) w).trans (Nat.sub_le _ _)
  dsimp only [outerHB, outerFB, sessQueryMaxF8]
  omega

private theorem hfQ_arith (ℓ n Δ q tS : ℕ) : n + 4 ≤ Hmax (outerHB ℓ n) Δ q + tS := by
  have hn : n + 4 ≤ outerHB ℓ n := by
    dsimp only [outerHB, outerFB, sessQueryMaxF8]
    omega
  dsimp only [Hmax]
  exact hn.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem outerHB_pos (ℓ n : ℕ) : 0 < outerHB ℓ n :=
  Nat.lt_of_lt_of_le (by norm_num : 0 < 2 ^ 36) (Nat.le_add_left (2 ^ 36) (outerFB ℓ n))

private theorem outerFB_succ_lt_outerHB (ℓ n : ℕ) : outerFB ℓ n + 1 < outerHB ℓ n :=
  Nat.add_lt_add_left (by norm_num : 1 < 2 ^ 36) (outerFB ℓ n)

private theorem outerSessTS_ge_142 (ℓ : ℕ) : 142 ≤ outerSessTS ℓ :=
  Nat.le_trans (by norm_num : 142 ≤ 2 ^ 32) (Nat.le_add_left (2 ^ 32) (4096 * ℓ))

private theorem fig8AnsCap_pos (ℓ q n : ℕ) (g₀ : SMTag) : 1 ≤ fig8AnsCap ℓ q n g₀ := by
  cases g₀ <;> simp only [fig8AnsCap] <;> omega

private theorem fig8DFAnsCap_pos (ℓ q n : ℕ) (g₀ : SMTagDF) : 1 ≤ fig8DFAnsCap ℓ q n g₀ := by
  cases g₀ <;> simp only [fig8DFAnsCap] <;> omega

/-- **`OuterSimPkg → NatCodecHolesRB`** on `outerFB`, `outerHB`, `outerDst`, `outerSessTD`,
`outerSessTS`, `outerSessXI`, `outerSessXS`, `outerSessXF`. -/
theorem outerSimPkg_to_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqcR : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (hqcOK :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @Computational.Proofs.WordRAM.Compile.CompCompileOn.QueryCodeOKOn _
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) Ans 35 (fun _ => True)
        (reSampQC f qc))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps (fun o => sessOkOpB o = true) R)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ) R) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    let cc := sessPhaseCodecCode ℓ Pt w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ)
    let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans (Q_sess ℓ n) E_spqr EC_re R_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ
      ((advWire ℓ Pt W (gameOf (SessG ℓ)) () ()).withBridge (wireBridgeT J_re))
      pkg.Reach () q := by
  intro hw0 J f J_re BR E_spqr EC_re R_re cc Δ
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hGen : @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans E_spqr EC_re R_re :=
    sessRedGenOK1_spqrExtCode hw64 hw192 (atomicSpqrStateSplitTbl ℓ Pt w)
      (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64)
      (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w)
      hI qc R hOps hqcOK
  obtain ⟨XI, hXI, hbI⟩ := pkg.xInit
  obtain ⟨XS, hXS, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF, hbF⟩ := pkg.xFin
  have hSzI : R.init.size ≤ 2 ^ 25 := sz_init_le pkg.sizeBound
  have hSzS : R.handle.size ≤ 2 ^ 25 := sz_handle_le pkg.sizeBound
  have hSzF : R.finish.size ≤ 2 ^ 25 := sz_finish_le pkg.sizeBound
  have hReqI := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc hqcR R.init
  have hReqS := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc hqcR R.handle
  have hReqF := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc hqcR R.finish
  have hLayI : LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_re.init) :=
    ⟨by decide, outerHB_pos ℓ n, lay_room_le (outerFB ℓ n) _ R.init.size hReqI hSzI⟩
  have hLayS : LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_re.handle) :=
    ⟨by decide, outerHB_pos ℓ n, lay_room_le (outerFB ℓ n) _ R.handle.size hReqS hSzS⟩
  have hLayF : LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_re.finish) :=
    ⟨by decide, outerHB_pos ℓ n, lay_room_le (outerFB ℓ n) _ R.finish.size hReqF hSzF⟩
  have hWidth := sessionRAMTimeMax_fits_outerSess hw64 hℓ hW
  obtain ⟨hcI0, hcS0, hcF0⟩ := pkg.costBound
  have hcI := liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R.init
  have hcS := liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R.handle
  have hcF := liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R.finish
  have hΔI : cc.tD + (35 * R_re.init.cost + outerSessXI ℓ) ≤ Δ := delta_init_le (outerSessTD n) _ _ ℓ n q hcI hcI0
  have hΔS : cc.tD + (35 * R_re.handle.cost + outerSessXS ℓ n q) ≤ Δ :=
    delta_step_le (outerSessTD n) _ _ (outerSessXS ℓ n q) q hcS hcS0
  have hΔF : cc.tD + (35 * R_re.finish.cost + outerSessXF) ≤ Δ := delta_fin_le (outerSessTD n) _ _ ℓ n q hcF hcF0
  obtain ⟨htDb, htDq⟩ := outerSessTD_covers (ℓ := ℓ) (Pt := Pt) (n := n) hw192
  have hlI := (hGen.init hXI).1 [1] outerDst (1 + cc.desLen .unit + 5)
  have hlS := (hGen.handle hXS).1 [0, 1] outerDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
  have hlF := (hGen.finish hXF).1 [0, 1] outerDst (cc.desLen .bool + 5)
  have hHBq : 1 + wordsFor w n ≤ outerHB ℓ n := hHBq_arith ℓ w n hw0 hw192
  have hfQ : Fits w (n + 4) := fits_mono (hfQ_arith ℓ n Δ q (outerSessTS ℓ)) hWidth
  obtain ⟨hdI, hdS, hdF, hsI, hsS, hsF⟩ := sessPhaseCodec_natHoles_tight (ℓ := ℓ) (Pt := Pt)
    (w := w) (Nat.le_trans (by decide : 3 ≤ 64) hw64) RAMMacros.none hPt E_spqr EC_re R_re
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ q n
    (outerSessTD n) (outerSessTS ℓ) htDb htDq (outerSessTS_ge_142 ℓ)
    ((advWire ℓ Pt W (gameOf (SessG ℓ)) () ()).withBridge (wireBridgeT J_re))
    rfl rfl rfl rfl rfl hlI hlS hlF
    (outerFB_succ_lt_outerHB ℓ n) hHBq hfQ
  refine
    { hw0 := hw0, extOK := sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide),
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR =>
        hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := hdI
      desStep := hdS
      desFin := hdF
      serInit := hsI
      serStep := fun k t s hk ht hR => by
        obtain ⟨Out, hSer, hDec⟩ := hsS t
        exact ⟨smRTFitsTS ℓ Pt (outerSessTS ℓ) t, Out,
          fun v hv => pkg.outFitsTS k t s hk ht hR (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR)
            (pkg.qinVal t ht) v hv,
          hSer, fun bs v _ hOut => hDec bs v.1 hOut⟩
      serFin := fun _ _ _ _ _ => by
        obtain ⟨P_out, Out, hP, hSer, hDec⟩ := hsF
        exact ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hOut => hDec bs v hOut⟩
      fitsInit := pkg.fitsInit
      fitsStep := fun k t _ s hk ht _ hR =>
        pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR => pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := pkg.reachInit
      reachStep := pkg.reachStep }

/-- **End-to-end `OuterSimPkg → SessAdvUnliftSimHoles` at `sessOpAnsCap ℓ`** (`outerFB`, `outerHB`,
`outerDst`, `outerSessTD`, `outerSessTS`, `outerSessXI`, `outerSessXS`, `outerSessXF`) on
`(sessionClassesAbs …).sess`! -/
theorem outerSimPkg_to_sessAdvSimHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {WFit : (t : W.Domain) → W.Range t → Prop}
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqcR : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (hqcOK :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @Computational.Proofs.WordRAM.Compile.CompCompileOn.QueryCodeOKOn _
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) Ans 35 (fun _ => True)
        (reSampQC f qc))
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
      Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps (fun o => sessOkOpB o = true) R)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ) R) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC := sessBaseExtCodeC w hw0 qc
    let cc := sessPhaseCodecCode ℓ Pt w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ)
    let p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
      { B := 35, E := E_spqr, EC := EC,
        rc := nativeRC E_spqr EC RL cc (outerFB ℓ n) (outerHB ℓ n) outerDst
          (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }
    SessAdvUnliftSimHoles WFit hI (gameOf (SessG ℓ)) w q (sessionClassesAbs Pt ℓ w n q).sess p R := by
  intro hw0 RL E_spqr EC cc p
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hPt512 : ∀ x : Pt, (BitCodec.encode x).length ≤ 512 := by
    obtain ⟨k, hk, h⟩ := hPtF
    exact fun x => (h x).le.trans hk
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hNat := outerSimPkg_to_natCodecHolesRB hWin (ptBitsOf_spec hPtF).2 hℓ hW hI qc hqcR hqcOK R hOps pkg
  have hRB := hNat.toRB (by decide)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 23 hw192) 30).trans (by decide : 23 * 192 + 30 ≤ 128 * 35))
  have hrcEq : nativeRC E_spqr (reSampEC f EC) (reSampR f RL) cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF =
      p.rc :=
    nativeRC_reSampR_eq f E_spqr EC RL cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  rw [hrcEq] at hRB
  exact sessAdvSimHoles_of_redHolesRB_opCap hI (gameOf (SessG ℓ)) hw64 hw192
    (sessionClassesAbs Pt ℓ w n q).sess p rfl R Ans (Q_sess ℓ n) _ pkg.Reach hRB hPrimA hPt512 hChDflt hChWFit
    (fun X hX => ⟨sessClass_queryBound X hX, sessClass_allGameQueries X hX⟩)

/-- **One-call `OuterSimPkg → SessAdvUnliftSimHoles` for `simFig8` (`SESS-ODF-1`)** on
`outerDFParams … (atomicSpqrStateSplitTbl ℓ Pt w)` at `sessOpAnsCap ℓ`. -/
theorem simFig8_sessAdvSimHoles_of_pkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (f8SessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8) :
    SessAdvUnliftSimHoles (sharedWF_f8 Pt ℓ w n q) (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simFig8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  dsimp only [outerDFParams]
  exact outerSimPkg_to_sessAdvSimHoles (WFit := sharedWF_f8 Pt ℓ w n q)
    (Ans := fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    hWin hPtF hℓ hW (fig8SmWireBij ℓ Pt)
    (f8SessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    (f8SessQueryCodeAll_opCap_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) le_rfl (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n))
    (f8SessQueryCodeAll_opCap_ok (B := 35) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin)
      (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ)) (fits_fig8AnsCap hWin hℓ hq32 hW)
      (fits_fig8CapNat hWin) hLawfulPt (ptBitsOf_spec hPtF).2 RAMMacros.none)
    (fun g' x' y o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [fig8ChalAnsA_opCap, SessOpAnsCap.sessAnsPred_opCap]; rw [ho]; exact hy
      · rcases g₂ with ⟨s, h⟩
        rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · injection ho with hEq; subst hEq; exact hy
      · cases ho)
    (fun g₀ x' => f8Default_chalAns_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (capPrim := 0) (capTag := fig8AnsCap ℓ q n) g₀
      (fig8AnsCap_pos ℓ q n g₀) x')
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8
    (v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit C K idA idB Dh encPt encT decT lam qep q) pkg

/-- **One-call `OuterSimPkg → SessAdvUnliftSimHoles` for `simDeliverForge` (`SESS-ODF-2`)** on
`outerDFParams … (atomicSpqrStateSplitTbl ℓ Pt w)` at `sessOpAnsCap ℓ`. -/
theorem simDeliverForge_sessAdvSimHoles_of_pkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfSessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge) :
    SessAdvUnliftSimHoles (sharedWF_df Pt ℓ w n q) (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  dsimp only [outerDFParams]
  exact outerSimPkg_to_sessAdvSimHoles (WFit := sharedWF_df Pt ℓ w n q)
    (Ans := dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    hWin hPtF hℓ hW (fig8SmDFWireBij ℓ Pt)
    (dfSessQueryCodeAll_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (dfSessQueryCodeAll_opCap_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) le_rfl (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n))
    (dfSessQueryCodeAll_opCap_ok (B := 35) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin)
      (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ)) (fits_fig8DFAnsCap hWin hℓ hq32 hW)
      (fits_fig8CapNat hWin) hLawfulPt (ptBitsOf_spec hPtF).2 RAMMacros.none)
    (fun g' x' y o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [dfChalAnsA_opCap, SessOpAnsCap.sessAnsPred_opCap]; rw [ho]; exact hy
      · rcases g₂ with ⟨s, h⟩
        rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · injection ho with hEq; subst hEq; exact hy
      · cases ho)
    (dfDefault_chalAns_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (capPrim := 0) (capTag := fig8DFAnsCap ℓ q n)
      (fig8DFAnsCap_pos ℓ q n))
    (fun g₀ x' y hy => sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
    (v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit C K idA idB Dh encPt encT decT lam qep q) pkg

end OuterSimBridge

end Computational.Proofs.WordRAM.Session.OuterDFSimBridge
