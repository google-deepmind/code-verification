/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf, sLayPt, sLayPtDesCode, and sLayPtDesLen appear in exported QueryCode definitions
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import ExtCode.sumInl, fsEMF0, RedQueriesIn, and QueryCodeOKOn appear in exported definitions and theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import SessRedParams, Fig8RedParams, and OuterDFRedParams appear in exported constructors
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Concrete Macro-Free `ExtCode`, `ExtCodeC`, `SessRedParams`, and `RedGenOK1` for Session (SC3)

**Not trusted.** Instantiates the `Type`-level compiler code parameters (`ExtCode`, `ExtCodeC`,
`SessRedParams`, `Fig8RedParams`, `OuterDFRedParams`) of `Session/Fig8Compile.lean` with concrete,
macro-free (`RAMMacros.none`) word-RAM code at the approved multiplier `B = 35` (`64 ≤ w ≤ 192`),
reusing the shared `Native/SessLayPt` (`ptBitsOf`, `sLayPt`, `sLayPtDesCode`, `sLayPt_desFOKN_of_fits`)
and `Session/FsExtCode` (`ExtCode.sumInl`, `fsEMF0`) infrastructure:

* **§1 Macro-free pure-op `ExtCode` (`fsPureExtCode`, `fig8PureExtCode`, `sessPureExtCode`),
  size/fuel kits, and `RedOps` transfer**:
  embeds `CompMFTable.compEMF ℓ Pt w` (`atomicPureOps ℓ Pt`) across `Ops.sum` via
  `FsExtCode.ExtCode.sumInl` into `atomicFsOps`, `atomicFig8Ops`, and `atomicSessionOps`; proves
  `compileExpr_sessPureExtCode_ok`, `sessPureExtCode_opTableOKSize`, `sessPureExtCode_extR`,
  `sessPureExtCode_extL`, and `sessPureExtCode_extWOp` under `RAMMacros.none`; and proves that
  `liftSessBaseRed` (via `sessTblL`) eliminates every non-pure op, transferring
  `RedOps (fun o => sessUnliftedOpB o = true)` (and `RedOps (fun o => fig8UnliftedOpB o = true)`
  via `fig8ToSessOps`) to `RedOps sessPureOpB` on `reSampR f (liftSessBaseRed … R)`.
* **§2 Static `QueriesIn` transfer (`sessFlatTag`)**:
  proves unconditionally that for every `atomicFig8Ops` reduction `R₀` (all 10 `Fig8CostedReds`
  fields and all 7 `DeliverForge` fields), `reSampR f (liftSessBaseRed … (fig8ToSessOps K decT R₀))`
  never queries `.spqr .spqrChainAddEpoch` (`RedQueriesIn (fun g => sessFlatTag g = true)`).
* **§3 `SessLayPt`-backed `QueryCode`, tag-local `sessTag_primOKC_at`, and `sessWireAnsA`**:
  uses `Native/SessLayPt` (`ptBitsOf Pt`, `sLayPt ℓ Pt`, `sLayPtDesCode`, `sLayPt_desFOKN_of_fits`)
  directly; proves tag-local `PrimOKC` (`sessTag_primOKC_at`) and universal primitive-tag
  `QueryCodeOKOn` (`mkSessQueryCodeOfChal_okOn_at`) for **any** `AnsPred` agreeing with
  `sessWireAnsA hI cap` on non-challenger tags; and closes `QueryCodeOKOn` on `sessFlatTag`
  **unconditionally** for `ckaTargetIface`, `prngTargetIface`, `extractPtPrfIface`, and
  `saltPrfTargetIface`, and up to `ChalTargetPrimOK` on challenger tags of `fsaeadHeaderIface`,
  `fig8SmIface`, and `fig8SmIfaceDF`.
* **§4 Concrete `sessBaseSampCode`, `sessBaseExtCodeC`, `SessRedParams` / `Fig8RedParams` /
  `OuterDFRedParams` constructors, and end-to-end `RedGenOK1` theorems**:
  proves `reSampEC_sessBaseExtCodeC_eq` (`rfl` to `asmExtCodeC (atomicSampCodeR …)`), discharges
  `SampCodeOK` via `atomicSampCodeR_ok35'` and `CompMapCfmOK` via `concreteCompMapCfmCode_ok`, and
  establishes closed `RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt)` for all 12 CKA/PRNG reductions in
  `Fig8CostedReds` and `OuterDF` (plus `PtPrfG` and `SaltPrfG`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMProgram RAMInstr RAMCfg
  Fits packBits wordBits wordsFor writeWords)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface CostedReduction GameCodec UniformSamplerTag
  AtomicSort AtomicBaseUnif AtomicUnifBase AtomicPureOp AtomicSymOp AtomicGroupOp AtomicSpqrKemOp
  AtomicCurveCheckOp CKATag PRNGTag FSAEADTag SMTag SMTagDF PK PtT BV256 PlainT lpubT lpubOfV
  lctT lctOfV ckaStT ckaStOfV fsSendStT fsSendStOfV fsRecvStT fsRecvStOfV fsRrT fsRrDec
  derivedMsgKeysT atomicSig atomicPureOps atomicPtEncOps atomicPtDecOps atomicCurveCheckOps
  atomicSymOps atomicGroupOps atomicSpqrKemOps atomicFsOps atomicFig8Ops atomicSessionOps
  ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIface fig8SmIfaceDF extractPtPrfIface
  saltPrfTargetIface liftRen top2Ren)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG PrngG FsG Fig8G Fig8DFG PtPrfG SaltPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec instBitCodecSessCod)

namespace Computational.Proofs.WordRAM.Session.Fig8ExtCode

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ qFree guardQ liftE
  liftC liftRed WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL symOutInv grpOutInv spqrOutInv)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp AnsPred FrameDiscipline
  ValFitsW exprFitsW wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT fits_mono)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG_ret JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ PrimOKC.mono_time TailPre TailPost
  envHead envHead_cons framePre_head guardRun_queryThen mem_gsupp_query qSeg1 qSeg1_exec
  qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen runIn_none_of_block
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  queryTailN)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode blockAt_cast compileExpr
  exprLen exprReq exprExtra)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC CompXB compileComp compLen
  compReq genC_bind)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC genC_ite genC_caseOpt genC_caseSum
  genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_findM genC_anyM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps ExtWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK SampW SampL SampR
  QueryCode CompMapCfmCode CompMapCfmOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR compOps_reSampC
  queriesIn_reSampC)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35'
  atomicSampCodeR_W atomicSampCodeR_L atomicSampCodeR_R)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compMFOpB compMFOpB_covers
  compEMF_extOKOn_opB compOpW compSz)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp exprOps_exprUnInl exprUnInl
  exprUnInl_cost exprUnInl_eval)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt
  sLayPt_layEnc_eq_sLay layNoNatTag_sLayPt sLayPtDesCode sLayPtDesLen sLayPtDesCode_length
  sLayPt_desFOKN_of_fits)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl symCod_adm grpCod_adm spqrCod_adm
  symCod_layEnc grpCod_layEnc spqrCod_layEnc sLay_ckaSt_layEnc
  singleOracleSigma_encode_split addOracleSigma_encode_split sessPrimAdd_encode_inl
  sessPrimAdd_encode_inr ckaCod_adm prngCod_adm saltPrfCod_adm)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerCode_length SerKeepN
  serKeepN_regFp_regQ nwSer_serFOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13 spqrOpFlat
  symOpDomSer symOpDomSer_bits grpOpDomSer grpOpDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits
  ptEncDomSer ptEncDomSer_bits ptDecDomSer ptDecDomSer_bits curveOpDomSer curveOpDomSer_bits
  samplePtDomSer samplePtDomSer_bits ckaChalSer ckaChalSer_bits_inr prngChalSer
  prngChalSer_bits_inr extractPtPrfChalSer extractPtPrfChalSer_bits_inr saltPrfChalSer
  saltPrfChalSer_bits_inr layNoNatTag lawful_wireBij_domCodec)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl exprOps_isInlOp_of_sumElim
  compileExpr_sumInl_eq exprLen_sumInl_eq exprReq_sumInl_eq exprExtra_sumInl_eq
  exprFitsW_exprUnInl sumInl_extR sumInl_extL sumInl_extWOp fsEMF0
  fsEMF0_opTableOKSize fsEMF0_extR fsEMF0_extL fsEMF0_extWOp)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij prngWireBij fsaeadHeaderWireBij
  fig8SmWireBij fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE inlOpsC fig8ToSessOps
  withAtomicSmp withBaseSmp ptStbl sessBaseIface sessBaseWireBij noSamp isSamplePt
  dropSamplePtC liftSessBaseRed reSampEC sessReSampFn sessReSampWireBij cka_primAdd_domain
  prng_primAdd_domain SessRedParams Fig8RedParams OuterDFRedParams)

/-! ## 1. Macro-free pure-op `ExtCode` (`sessPureExtCode`), size/fuel kits, and `RedOps` transfer -/

section PureExtCode

/-- Chainable `GenOK` transport across `FsExtCode.ExtCode.sumInl O₂ E₁` from any `GenOK` family on
`E₁` (reusing `FsExtCode.compileExpr_sumInl_eq` and `PureifyOps.exprUnInl`). -/
theorem compileExpr_sumInl_genOK {S : Sig} {O₁ O₂ : Ops S} {P₁ : O₁.Op → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (E₁ : ExtCode O₁)
    (hExpr₁ : ∀ {Γ : List (Ty S)} {t : Ty S} (e₁ : Expr O₁ Γ t), ExprOps P₁ e₁ →
      GenOK w M enc B (compileExpr w E₁ e₁) (exprLen E₁ e₁) (exprReq E₁ e₁) (exprExtra E₁ e₁) e₁)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) :
    GenOK w M enc B (compileExpr w (ExtCode.sumInl O₂ E₁) e)
      (exprLen (ExtCode.sumInl O₂ E₁) e) (exprReq (ExtCode.sumInl O₂ E₁) e)
      (exprExtra (ExtCode.sumInl O₂ E₁) e) e := by
  have hinl : ExprOps IsInlOp e := exprOps_isInlOp_of_sumElim e he
  have he₁ : ExprOps P₁ (exprUnInl e hinl) := exprOps_exprUnInl e hinl he
  obtain ⟨hl, time, hb, hok⟩ := hExpr₁ (exprUnInl e hinl) he₁
  rw [compileExpr_sumInl_eq w E₁ e hinl, exprLen_sumInl_eq E₁ e hinl,
    exprReq_sumInl_eq E₁ e hinl]
  refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk ρ hb' ι spec _ _ => ?_⟩
  · rw [exprExtra_sumInl_eq E₁ e hinl ρ, ← exprUnInl_cost e hinl]
    exact hb ρ
  · obtain ⟨g, hg⟩ := hok p offs dst room o hr hblk ρ hb' (spec := spec)
    refine ⟨g, hg.mono
      (fun _ ⟨hpc, hfp, hfw⟩ => ⟨hpc, hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩)
      (fun _ _ _ hp => ?_) le_rfl⟩
    rw [exprUnInl_eval e hinl ρ] at hp
    exact hp


/-- Concrete macro-free pure-op `ExtCode` for `atomicFig8Ops` via `FsExtCode.ExtCode.sumInl`. -/
@[expose] def fig8PureExtCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (w : ℕ) : ExtCode (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  ExtCode.sumInl _ (fsEMF0 ℓ Pt C encT w)

/-- **Concrete macro-free pure-op `ExtCode` for `atomicSessionOps`**: embeds `CompMFTable.compEMF`
along `FsExtCode.ExtCode.sumInl`. Since `sessTblL` tables every non-pure operator into a query,
only `.inl (.inl (.inl (.inl p)))` (`AtomicPureOp`) nodes ever reach `compileExpr`. -/
@[expose] def sessPureExtCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) :
    ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  ExtCode.sumInl _ (ExtCode.sumInl _ (fig8PureExtCode ℓ Pt C Dh encPt encT lam w))

/-- Post-lift operator predicate on `atomicSessionOps`: only pure ops satisfying `compMFOpB`
(byte-array literal lengths `≤ 128`). -/
@[expose] def sessPureOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun o => compMFOpB o = true)
    (fun _ => False)) (fun _ => False)) (fun _ => False)) (fun _ => False)

/-- **Macro-free expression compilation correctness for `sessPureExtCode`** under any macro table
`M` (in particular `RAMMacros.none`) at `64 ≤ w`, `28 ≤ B`, `23 * w + 30 ≤ 128 * B`. -/
theorem compileExpr_sessPureExtCode_ok {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : ℕ} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) (M : RAMMacros)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps sessPureOpB e) :
    GenOK w M (aEnc ℓ Pt) B
      (compileExpr w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprExtra (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e) e := by
  have h0 := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e₀ : Expr (atomicPureOps ℓ Pt) Γ' t') (he₀ : ExprOps (fun o => compMFOpB o = true) e₀) =>
    compileExpr_okOn (M := M) (enc := sEnc) (compEMF ℓ Pt w)
      (compEMF_extOKOn_opB ℓ Pt w B hw64 hB M) hB hw e₀ he₀
  have h1 := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e₁ : Expr (atomicFsOps ℓ Pt C encT) Γ' t') he₁ =>
    compileExpr_sumInl_genOK (O₂ := _) (compEMF ℓ Pt w) h0 e₁ he₁
  have h2 := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e₂ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' t') he₂ =>
    compileExpr_sumInl_genOK (O₂ := _) (fsEMF0 ℓ Pt C encT w) h1 e₂ he₂
  have h3 := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e₃ : Expr (Ops.sum (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))) Γ' t') he₃ =>
    compileExpr_sumInl_genOK (O₂ := _) (fig8PureExtCode ℓ Pt C Dh encPt encT lam w) h2 e₃ he₃
  exact compileExpr_sumInl_genOK (O₂ := _) _ h3 e he

/-- Operand size function lifted along `.inl` to `atomicSessionOps` (for `OpTableOKSize`). -/
@[expose] def sessPureOpSz (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (w : ℕ) :
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ
  | .inl (.inl (.inl (.inl o₁))) => compSz ℓ Pt w o₁
  | .inl (.inl (.inl (.inr _))) => fun _ => 0
  | .inl (.inl (.inr _)) => fun _ => 0
  | .inl (.inr _) => fun _ => 0
  | .inr _ => fun _ => 0

/-- Operator word-size bound lifted along `.inl` to `atomicSessionOps` (for `ExtWOp`). -/
@[expose] def sessPureOpW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (compOpW ℓ Pt) (fun _ => 0))
    (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

/-- `OpTableOKSize` for `sessPureExtCode` on `sessPureOpB` (`64 ≤ w`). -/
theorem sessPureExtCode_opTableOKSize (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw : 64 ≤ w) :
    OpTableOKSize (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w).opX
      sessPureOpB 1377 1377 (sessPureOpSz ℓ Pt w) := by
  rintro ((((o₁ | _) | _) | _) | _) ho x
  · exact fsEMF0_opTableOKSize ℓ Pt C encT w hw (.inl o₁) (compMFOpB_covers ℓ Pt w hw o₁ ho) x
  all_goals exact ho.elim

/-- `ExtR 7` for `sessPureExtCode` (`64 ≤ w`). -/
theorem sessPureExtCode_extR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw : 64 ≤ w) :
    ExtR 7 (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sumInl_extR (sumInl_extR (sumInl_extR (fsEMF0_extR ℓ Pt C encT w hw)))

/-- `ExtL C_L` for `sessPureExtCode` (`64 ≤ w`, `4225 ≤ C_L`). -/
theorem sessPureExtCode_extL (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw : 64 ≤ w)
    {C_L : ℕ} (hC : 4225 ≤ C_L) :
    ExtL C_L (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sumInl_extL (sumInl_extL (sumInl_extL (fsEMF0_extL ℓ Pt C encT w hw hC)))

/-- `ExtWOp N` for `sessPureExtCode` (`64 ≤ w`, `15 ≤ N`, `w ≤ N`). -/
theorem sessPureExtCode_extWOp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw : 64 ≤ w)
    {N : ℕ} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (sessPureOpW ℓ Pt) (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (fsEMF0_extWOp ℓ Pt C encT w hw hN hwN)))

/-! ### `RedOps` transfer across `inlOpsRed`, `fig8ToSessOps`, `liftSessBaseRed`, and `reSampR` -/

/-- Pre-lift operator predicate on `atomicFig8Ops`: pure ops satisfy `compMFOpB` (`≤ 128`-byte
literals); all tabled cryptographic/group ops (`ptEnc`, `sym`, `grp`) are unrestricted (`true`). -/
@[expose] def fig8UnliftedOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Bool
  | .inl (.inl p) => compMFOpB p
  | .inl (.inr _) => true
  | .inr _ => true

/-- Pre-lift operator predicate on `atomicSessionOps`: pure ops satisfy `compMFOpB` (`≤ 128`-byte
literals); all tabled ops (`ptEnc`, `sym`, `grp`, `ptDec`, `curve`, `spqr`) are unrestricted. -/
@[expose] def sessUnliftedOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => compMFOpB p
  | .inl (.inl (.inl (.inr _))) => true
  | .inl (.inl (.inr _)) => true
  | .inl (.inr _) => true
  | .inr _ => true

private theorem exprOps_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      ExprOps P e → ExprOps Q (inlOpsE (O₂ := O₂) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inlOpsE hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOps_inlOpsE hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_inlOpsE hPQ a h.1, exprOps_inlOpsE hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_inlOpsE hPQ a h.1, exprOps_inlOpsE hPQ b h.2.1, exprOps_inlOpsE hPQ c h.2.2⟩

private theorem compOps_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      CompOps P c → CompOps Q (inlOpsC (O₂ := O₂) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_inlOpsE hPQ e h
  | _, _, .bind c k, h => ⟨compOps_inlOpsC hPQ c h.1, compOps_inlOpsC hPQ k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_inlOpsE hPQ b h.1, compOps_inlOpsC hPQ c h.2.1, compOps_inlOpsC hPQ d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => ⟨exprOps_inlOpsE hPQ e h.1, compOps_inlOpsC hPQ body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_inlOpsE hPQ l h.1, compOps_inlOpsC hPQ p h.2.1, exprOps_inlOpsE hPQ mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_inlOpsE hPQ l h.1, exprOps_inlOpsE hPQ z h.2.1, compOps_inlOpsC hPQ f h.2.2⟩

theorem fig8ToSessOps_redOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd rIn aIn aOut out}
    (h : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    RedOps (fun o => sessUnliftedOpB o = true) (fig8ToSessOps K decT R₀) := by
  have hstep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      CompOps (fun o => fig8UnliftedOpB o = true) c →
      CompOps (fun o => sessUnliftedOpB (K := K) (decT := decT) o = true)
        (inlOpsC (inlOpsC c)) := fun c hc =>
    compOps_inlOpsC
      (P := fun o => sessUnliftedOpB (K := K) (decT := decT) (.inl o) = true)
      (fun _ ho => ho) (inlOpsC c)
      (compOps_inlOpsC
        (fun o ho => by rcases o with (p | _) | _ <;> exact ho) c hc)
  exact ⟨hstep R₀.init h.1, hstep R₀.handle h.2.1, hstep R₀.finish h.2.2⟩

private theorem sessTblL_post_ops {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop) :
    TblPostOps P (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
  intro o ho
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch ho
  all_goals trivial

private theorem sessTblL_or_pure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (hQ : sessUnliftedOpB o = true) :
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ sessPureOpB o := by
  rcases o with (((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _
  · exact Or.inr hQ
  all_goals exact Or.inl rfl

private theorem compOps_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (P : O.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC P c h.1 hc.1, compOps_dropSamplePtC P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC P c h.1 hc.2.1, compOps_dropSamplePtC P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC P f h hc.2.2⟩

/-- **`liftSessBaseRed` eliminates all non-pure ops**, leaving only `sessPureOpB` pure ops. -/
theorem liftSessBaseRed_redOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessUnliftedOpB o = true) R) :
    RedOps sessPureOpB (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) := by
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_liftC
      (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (sessTblL_post_ops sessPureOpB) c
      (CompOps.mono sessTblL_or_pure c hc)
  exact ⟨compOps_dropSamplePtC sessPureOpB _ _ (hlift R.init h.1),
    compOps_dropSamplePtC sessPureOpB _ _ (hlift R.handle h.2.1),
    compOps_dropSamplePtC sessPureOpB _ _ (hlift R.finish h.2.2)⟩

/-- **`reSampR` + `liftSessBaseRed` preserves `RedOps sessPureOpB`.** -/
theorem reSamp_liftSessBaseRed_redOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessUnliftedOpB o = true) R) :
    RedOps sessPureOpB (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  have hb := liftSessBaseRed_redOps h
  exact ⟨(compOps_reSampC f sessPureOpB _).mpr hb.1,
    (compOps_reSampC f sessPureOpB _).mpr hb.2.1,
    (compOps_reSampC f sessPureOpB _).mpr hb.2.2⟩

/-- **`reSampR` + `liftSessBaseRed` + `fig8ToSessOps` preserves `RedOps sessPureOpB`.** -/
theorem reSamp_liftFig8_redOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    RedOps sessPureOpB
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) :=
  reSamp_liftSessBaseRed_redOps f (fig8ToSessOps_redOps K decT h)

end PureExtCode

/-! ## 2. Static `QueriesIn` transfer (`sessFlatTag`) across `fig8ToSessOps` and `liftSessBaseRed` -/

section FlatQueries

/-- Tag predicate on `sessBaseIface` selecting all 31 flat `SessOp`s, `.samplePt`, and all target
challenger tags `.inr (.inr g₀)` (excluding only the list-domain `.spqr .spqrChainAddEpoch`). -/
@[expose] def sessFlatTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool
  | Sum.inl ⟨.inr o, _⟩ => spqrOpFlat o
  | _ => true

/-- Operator predicate on `atomicSessionOps` excluding `.inr .spqrChainAddEpoch`. -/
@[expose] def noSpqrAddEpochOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop
  | .inr o => spqrOpFlat o = true
  | .inl _ => True

private theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC U c h.1 hc.1, queriesIn_dropSamplePtC U k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC U c h.1 hc.1, queriesIn_dropSamplePtC U d h.2 hc.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc | _, _, .consumeFirstM _ _ body _, h, hc
  | _, _, .foldM _ _ _ body, h, hc => queriesIn_dropSamplePtC U body h hc

private theorem queriesIn_all {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U : I.Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_all hU c, queriesIn_all hU k⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      queriesIn_all hU body

/-- Any `atomicSessionOps` reduction avoiding `.spqr .spqrChainAddEpoch` lifts to `sessFlatTag`. -/
theorem liftSessBaseRed_queriesIn_flat {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps noSpqrAddEpochOp R) :
    RedQueriesIn (fun g => sessFlatTag g = true)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) := by
  have hQU : ∀ o, noSpqrAddEpochOp o →
      ∀ (ho : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true),
      sessFlatTag (I := I) (Sum.inl ⟨o, ho⟩) = true := by
    rintro (o | o) hQ _
    · rfl
    · exact hQ
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_liftC
      (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (U := fun g => sessFlatTag (I := I) g = true)
      (fun _ _ => rfl) c (CompOps.mono hQU c hc) (queriesIn_all (fun _ => rfl) c)
  exact ⟨queriesIn_dropSamplePtC _ _ _ (hlift R.init h.1),
    queriesIn_dropSamplePtC _ _ _ (hlift R.handle h.2.1),
    queriesIn_dropSamplePtC _ _ _ (hlift R.finish h.2.2)⟩

private theorem exprOps_true {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun _ => True) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => ⟨trivial, exprOps_true a⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_true a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ⟨exprOps_true a, exprOps_true b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ⟨exprOps_true a, exprOps_true b, exprOps_true c⟩

private theorem compOps_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun _ => True) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_true e
  | _, _, .bind c k => ⟨compOps_true c, compOps_true k⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ⟨exprOps_true b, compOps_true c, compOps_true d⟩
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      ⟨exprOps_true e, compOps_true body⟩
  | _, _, .consumeFirstM _ l p mk => ⟨exprOps_true l, compOps_true p, exprOps_true mk⟩
  | _, _, .foldM _ l z f => ⟨exprOps_true l, exprOps_true z, compOps_true f⟩

/-- **Every `atomicFig8Ops` reduction `R₀` unconditionally satisfies `RedQueriesIn sessFlatTag`**
after `fig8ToSessOps`, `liftSessBaseRed`, and `reSampR` (since `atomicFig8Ops` contains zero SPQR
operators). -/
theorem reSamp_liftFig8_queriesIn_flat {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    RedQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => sessFlatTag g = true)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) := by
  have hstep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t),
      CompOps (noSpqrAddEpochOp (K := K) (decT := decT)) (inlOpsC (inlOpsC c)) := fun c =>
    compOps_inlOpsC (P := fun _ => True) (fun _ _ => trivial) (inlOpsC c)
      (compOps_inlOpsC (P := fun _ => True) (fun _ _ => trivial) c (compOps_true c))
  have hb := liftSessBaseRed_queriesIn_flat (I := I) (R := fig8ToSessOps K decT R₀)
    ⟨hstep R₀.init, hstep R₀.handle, hstep R₀.finish⟩
  exact ⟨(queriesIn_reSampC f _ _).mpr hb.init,
    (queriesIn_reSampC f _ _).mpr hb.handle,
    (queriesIn_reSampC f _ _).mpr hb.finish⟩

end FlatQueries

/-! ## 3. `SessLayPt`-backed native `QueryCode`, tag-local `PrimOKC`, and `sessWireAnsA` -/

section NativeQuery

open Classical in
/-- Tag-local `QueryGN.queryPrimOKN`: requires the answer-guard `AGuardOK` for `A₀` and agreement
`∀ x y, A g x y ↔ A₀ g x y` **only at the single tag `g` being compiled** (so primitive tags compile
with `pqLenGuardBlk cap` even when challenger tags `.inr (.inr g₀)` carry a stronger `ValFitsW`-
relativized `AnsPred`). -/
theorem queryPrimOKN_atTag {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (hAg : ∀ x y, A g x y ↔ A₀ g x y)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) := by
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]
    simpa using hdec x
  refine ⟨codeQueryN_length hlS hlG hlD, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (L (envHead ρ)) + 12, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o _ hblk ρ hb
  cases ρ with
  | cons x ρ' =>
  simp only [envHead_cons]
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD (L x) + 12 := ⟨_, rfl⟩
  rw [← hY]
  let qEncG := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
  let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧
      aEncG a = qEncG ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
        (TailPre w (aEncG a) qEncG hb dst (tD (bsf a).length))
        (fun c c' => c' = gK c ∧
          TailPost w enc (I.cod g) a (aEncG a) hb dst (tD (bsf a).length) c c')
        (tG (aEncG a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := by
    intro a
    by_cases ha : A g x a
    · obtain ⟨hIn, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN hw g x a ((hAg x a).mp ha) (hG₀ p _ hBG) hB3 hKD
        (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A g x a → (aEncG a).length ≤ L x := fun a ha => hL x a ha
  have hbsL : ∀ a, A g x a → (bsf a).length ≤ L x := fun a ha => by
    have h1 := congrArg List.length (hbsf a ha).2
    have h2 := hLa a ha
    simp only [List.length_append] at h1
    omega
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := det_seq (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c (fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, _⟩ := framePre_head hc
      obtain ⟨_, _, _, _, _, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      refine ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], ?_⟩
      rw [hC]; exact fits_mono (by omega) hfit)
  have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c))
    (block_mono hH (fun _ _ h => h)
      (Post' := fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y c ∧
          SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c'))
      (fun _ _ _ hc _ h => ⟨h.2.1, hc, h.2.2⟩) le_rfl)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = qEncG.length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w qEncG).length ∧
      (packBits w qEncG).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
  have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
    intro c hc
    obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    exact fits_mono (by omega) hF
  have hin : ∀ c, PreQ c → ∃ rest,
      queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc
    obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec'⟩ := hOut' _ _ _ hO
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
      rw [hQ, ← packBits_length hw, hwsl]
    refine ⟨rest, ?_⟩
    unfold queryIn
    rw [hm, unpackWords_writeWords_take _ _ _ hwf]
    exact hdec'
  have hok : ∀ c a, PreQ c → A g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha
    obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    exact ⟨fits_mono (show (aEncG a).length ≤ _ by omega) hF,
      fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega) hF⟩
  have hK : ∀ a, A g x a → JSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
      (TailPre w (aEncG a) qEncG hb dst (tD (bsf a).length))
      (fun qc v c' => v = a ∧ c' = gK a qc ∧
        TailPost w enc (I.cod g) a (aEncG a) hb dst (tD (bsf a).length) qc c')
      (tG (L x) + 4 + tD (L x) + 3) (fun c => pure (some (a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet a (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha)
    have := hmD (hbsL a ha)
    omega
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A g x a →
      TailPre w (aEncG a) qEncG hb dst (tD (bsf a).length)
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) := by
    intro c a _ hc ha
    obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    have h3 := hmD (hbsL a ha)
    refine ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]
      exact fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega) hF
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; exact hfd
    · rw [hne c a regC (by decide)]
      exact fits_mono (show c.data.regs regC + (aEncG a).length + tD (bsf a).length ≤ _ by omega) hF
  have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T,
      runIn (spec := wireSpec I) w M p (o + (4 + lS) + 1) (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) T
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro c a hpc hc ha hok' T
    obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨_, hGB⟩ := hG₀ p _ hBG g x a (spec := wireSpec I)
    have ha₀ : ¬ A₀ g x a := mt (hAg x a).mpr ha
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha₀]))
      (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact hok'.2
    · rw [hne c a regQ (by decide)]; exact hQ
  have ht : ∀ c a, PreQ c → A g x a → 1 + wordsFor w (c.data.regs regQ) +
      (packBits w (aEncG a)).length + (tG (L x) + 4 + tD (L x) + 3) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD (L x) + 3) := by
    intro c a hc ha
    obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEncG a)
    have := hLa a ha
    omega
  have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen
    (spec := wireSpec I) (o := o + (4 + lS)) (lK := lG + 4 + lD + 3)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A g x a) hok hK
    hpre hbad
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]; omega)
    ht
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD
    obtain ⟨_, _, h0, hwin, hbhp, hfit', -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOut' _ _ _ hO
    subst hc₁
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
      rw [hhp, hHp1]
    refine (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, ?_⟩, ?_, ?_, ?_, h0, ?_, ?_, ?_⟩
    · rw [hm, hC1, hM1, hhp']
    · rw [hn]
    · rw [hcur, hC1, hhp', hwslen]
    · rw [← hwslen]; exact hwsl
    · rw [hhp']; exact hbhp
    · rw [hfp]; omega
    · rw [hhp']; exact hfit')
  rw [show lS + lG + lD + 12 = 4 + lS + (1 + (lG + 4 + lD + 3)) by omega]
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ ?_⟩
  · simp only [obind_pure_some]
    exact guardRun_queryThen A g x (fun a => gK a (queryCfg (spec := wireSpec I) w
      (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hva, hc₂, hTP⟩
    subst v
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOut' _ _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨_, _, _, hwin, hbhp, _, -⟩ := hFP0
    subst hc₁ hc₂
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
      rw [hhp, hHp1]
    have hcC : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regC =
        c.data.regs regHp + (packBits w qEncG).length := by
      rw [hcur, hC1, hwslen]
    have hqfp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regFp (by decide)
    have hqhp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regHp (by decide)
    have hqC := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regC (by decide)
    have h1 := hLa a ha
    have h2 := hbsL a ha
    have h3 := hmD h2
    have h4 : (packBits w qEncG).length ≤ tS x := by rw [← hwslen]; exact hwsl
    refine ⟨?_, mem_gsupp_query A g x a ha⟩
    dsimp only [FrameDiscipline]
    refine ⟨by rw [hTfp, hqfp, hfp], ?_, ?_, ?_, ?_⟩
    · rw [hqhp, hhp'] at hTle; exact hTle
    · rw [hqC, hcC] at hTle'; omega
    · rw [hqfp, hfp] at hTR; exact hTR
    · intro i hi hne'
      have hi' : i ≠ c.data.regs regFp + dst := by omega
      rw [hTbelow i (by rw [hqC, hcC]; omega) (by rw [hqfp, hfp]; exact hi')]
      show writeWords _ _ _ i = _
      rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
        writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]
  · rw [hY]; omega

/-! ### Universal `sessWireAnsA` length guard across all `[OracleRangeCodec W]` Session games -/

/-- Encoded answer suffix bits of a `(sessPrimSpec ℓ Pt + W)` query/answer pair. -/
@[expose] def primAddAnsBits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W] :
    (q : (sessPrimSpec ℓ Pt + W).Domain) → (sessPrimSpec ℓ Pt + W).Range q → List Bool
  | .inl p, a => (instBitCodecSessCod ℓ Pt p.1).encode a
  | .inr w, a => (OracleRangeCodec.codec (G := W) w).encode a

/-- Answer-length predicate `|primAddAnsBits …| ≤ cap` on `sessBaseIface` (also valid verbatim on
`reSampI (sessBaseIface …) f`, whose tags, domains, and codomains are definitionally identical). -/
@[expose] def sessWireAnsA {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (cap : ℕ) :
    AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  fun g x y => (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length ≤ cap

private theorem primAdd_sigma_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a) :
    ∀ (q : (sessPrimSpec ℓ Pt + W).Domain) (a : (sessPrimSpec ℓ Pt + W).Range q),
      BitCodec.encode (⟨q, a⟩ :
          Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q) =
        BitCodec.encode q ++ primAddAnsBits q a
  | .inl p, a => sessPrimAdd_encode_inl p a
  | .inr w, a => sessPrimAdd_encode_inr w a _ (hSplitW w a)

theorem sessWire_pair_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote)
    (y : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote) :
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    B.pairCodec.encode ⟨⟨g, x⟩, y⟩ =
      B.domCodec.encode ⟨g, x⟩ ++ primAddAnsBits (B.toQ g x) (B.ansFwd g x y) := by
  intro B
  exact primAdd_sigma_split hSplitW (B.toQ g x) (B.ansFwd g x y)

/-- `pqLenGuardBlk cap` satisfies `AGuardOK` for `sessWireAnsA hI cap` on `reSampI (sessBaseIface …) f`
for **every** `[OracleRangeCodec W]` game with `hSplitW`. -/
theorem pqLenGuardBlk_sessWireAnsA_ok {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (M : RAMMacros) (p : RAMProgram numRegs) (o : ℕ) (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    @AGuardOK _ _ _
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      w M (sessWireAnsA hI cap)
      (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
      (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
      p o 5 regQ regC regT (fun _ => 4) := by
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  exact lenGuardOK
    (fun g x y => (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length)
    (fun _ _ _ => Iff.rfl)
    (fun g x y => by
      have hsp := sessWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length =
        (B.domCodec.encode ⟨g, x⟩).length + _
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

/-- Tag-local native `PrimOKC` on `reSampI (sessBaseIface …) f` using `SessLayPt.sLayPtDesCode`,
for **any** `A : AnsPred` agreeing with `sessWireAnsA hI cap` at `g`. -/
theorem sessTag_primOKC_at {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hAg : ∀ x y, A g x y ↔ sessWireAnsA hI cap g x y)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hno : layNoNatTag
      (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) =
      true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w Lx + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hnoPt : layNoNatTag (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) = true :=
    (layNoNatTag_sLayPt (J_base.cod g) (adm_noTbl _ ha)).trans hno
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  refine queryPrimOKN_atTag
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := sessWireAnsA hI cap)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) v ∧
        Fits w bs.length)
    hw0 (g : J_re.Tag) hAg (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (J_base.cod g) (adm_noTbl _ ha))
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw0 hPt (J_base.cod g) ha hnoPt M p o hb hblk)
    (fun x y hy =>
      have hy0 := (hAg x y).mp hy
      ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
       ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) (adm_noTbl _ ha) y).symm,
        fits_mono hy0 hcap⟩,
       sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy => by
      have hy0 := (hAg x y).mp hy
      have hsp := sessWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
        (BitCodec.encode (B.toQ g x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left hy0 _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w)

/-- Specialization of `sessTag_primOKC_at` to `A = sessWireAnsA hI cap`. -/
theorem sessTag_primOKC {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hno : layNoNatTag
      (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) =
      true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (sessWireAnsA hI cap)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w Lx + 12) :=
  sessTag_primOKC_at hw0 hcap hPt hLawful hSplitW hI M g (fun _ _ => Iff.rfl) ha hno S0 hbits hlay

/-! ### Concrete `mkSessQueryCodeOfChal` over `SessLayPt` -/

/-- Reindex a `QueryCode I` onto `reSampI I f` (identity on all fields). -/
@[expose] def reSampQC {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (qc : QueryCode I) : QueryCode (reSampI I f) :=
  ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩

/-- Concrete per-tag native query code on `sessBaseIface` using `SessLayPt.sLayPtDesCode`. -/
@[expose] def mkSessPrimTagCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    Gen × ℕ × ℕ × (((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ) :=
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  let codT := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g
  (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode w hw0 codT hcod) (5 + S0.len + 5) 5,
   (5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 codT hcod + 12,
   1,
   fun x =>
     let Lx := (BitCodec.encode (B.toQ g x)).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 +
       ndesTD (sLayPt ℓ Pt codT hcod) w Lx + 12)

/-- Assemble a concrete `QueryCode` on `sessBaseIface` from all 31 flat `SessOp` serializers
(`SessQuerySer`), `samplePtDomSer`, and a target-challenger `QueryCode` `chalQC : QueryCode I`. -/
@[expose] def mkSessQueryCodeOfChal {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let entry : (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      Gen × ℕ × ℕ × (((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ)
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        mkSessPrimTagCode hI w hw0 cap (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        mkSessPrimTagCode hI w hw0 cap (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        mkSessPrimTagCode hI w hw0 cap (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        mkSessPrimTagCode hI w hw0 cap (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        mkSessPrimTagCode hI w hw0 cap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        mkSessPrimTagCode hI w hw0 cap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          mkSessPrimTagCode hI w hw0 cap
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          (fun _ _ _ => [], 0, 1, fun _ => 0)
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        mkSessPrimTagCode hI w hw0 cap
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => (chalQC.gQ g₀, chalQC.lQ g₀, chalQC.rQ g₀, chalQC.XQ g₀)
  { gQ := fun g => (entry g).1
    lQ := fun g => (entry g).2.1
    rQ := fun g => (entry g).2.2.1
    XQ := fun g => (entry g).2.2.2 }

/-- Build the challenger `QueryCode I` for any table-free `adm` target interface `I` (such as
`ckaTargetIface`, `prngTargetIface`, `fsaeadHeaderIface`, `extractPtPrfIface`, `saltPrfTargetIface`)
from its `[true]`-prefixed `NSerI` serializer `chalSer` using `SessLayPt.sLayPtDesCode`. -/
@[expose] def mkNativeChalQueryCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    (chalSer : (g₀ : I.Tag) → NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) :
    QueryCode I where
  gQ g₀ := codeQueryN (nwSerCode (chalSer g₀) regX) (pqLenGuardBlk cap)
    (sLayPtDesCode w hw0 (I.cod g₀) (adm_noTbl _ (hadm g₀))) (5 + (chalSer g₀).len + 5) 5
  lQ g₀ := (5 + (chalSer g₀).len + 5) + 5 +
    sLayPtDesLen w hw0 (I.cod g₀) (adm_noTbl _ (hadm g₀)) + 12
  rQ _ := 1
  XQ g₀ x :=
    let Lx := (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length + cap
    2 * (5 + (chalSer g₀).time x + 5) + Lx + 4 +
      ndesTD (sLayPt ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) w Lx + 12

/-- **Universal primitive-tag `QueryCodeOKOn` theorem (relativized `AnsPred` form)**: for **every**
`[OracleRangeCodec W]` game with `hSplitW` and **every** `A : AnsPred` agreeing with
`sessWireAnsA hI cap` on non-challenger tags, all 31 flat `SessOp` tags + `.samplePt` in
`mkSessQueryCodeOfChal` satisfy `PrimOKC` at `RAMMacros.none`, reducing `QueryCodeOKOn … sessFlatTag`
purely to the `.inr (.inr g₀)` target challenger tags! -/
theorem mkSessQueryCodeOfChal_okOn_at {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hAprim : ∀ g x y, (∀ g₀, g ≠ .inr (.inr g₀)) → (A g x y ↔ sessWireAnsA hI cap g x y))
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec
      letI := BR.pairCodec
      PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        w M (aEnc ℓ Pt) A
        (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal hI w hw0 cap chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
  · exact nomatch h
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
        (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc PK _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc))
        (symCod_adm o) (by cases o <;> rfl)
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (symCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inr o)), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc))
        (grpCod_adm o) (by cases o <;> rfl)
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (grpCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
        (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · cases o with
    | decEncCheck =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩)
            (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
            (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
  · have ho : spqrOpFlat o = true := hU
    dsimp only [reSampQC, mkSessQueryCodeOfChal]
    simp only [ho, ↓reduceDIte]
    exact PrimOKC.mono_time
      (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inr o, h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc))
        (spqrCod_adm o) (by cases o <;> rfl)
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (fun _ y => (spqrCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact PrimOKC.mono_time
        (sessTag_primOKC_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
          (.inr (.inl ⟨.base .pt, h⟩))
          (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · exact hChal g₀

/-- Specialization of `mkSessQueryCodeOfChal_okOn_at` to `A = sessWireAnsA hI cap`. -/
theorem mkSessQueryCodeOfChal_okOn {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec
      letI := BR.pairCodec
      PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        w M (aEnc ℓ Pt) (sessWireAnsA hI cap)
        (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (sessWireAnsA hI cap) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal hI w hw0 cap chalQC)) :=
  mkSessQueryCodeOfChal_okOn_at hw0 hcap hPt hLawful hSplitW hI (fun _ _ _ _ => Iff.rfl) chalQC M
    hChal

/-! ### Concrete closed `QueryCode` + `QueryCodeOKOn` for `CkaG`, `PrngG`, `PtPrfG`, `SaltPrfG` -/

theorem ckaG_sigma_split {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (q : (CkaG Pt).Domain) (a : (CkaG Pt).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (CkaG Pt).Domain, (CkaG Pt).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := CkaG Pt) q).encode a :=
  addOracleSigma_encode_split
    (addOracleSigma_encode_split
      (addOracleSigma_encode_split
        (addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split)
        singleOracleSigma_encode_split)
      singleOracleSigma_encode_split)
    singleOracleSigma_encode_split q a

theorem prngG_sigma_split {Pt : Type} [BitCodec Pt]
    (q : (PrngG Pt).Domain) (a : (PrngG Pt).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (PrngG Pt).Domain, (PrngG Pt).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := PrngG Pt) q).encode a :=
  addOracleSigma_encode_split
    (addOracleSigma_encode_split
      (addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split)
      singleOracleSigma_encode_split)
    singleOracleSigma_encode_split q a

theorem fsG_sigma_split {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (q : (FsG Pt ℓ).Domain) (a : (FsG Pt ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := FsG Pt ℓ) q).encode a :=
  addOracleSigma_encode_split
    (addOracleSigma_encode_split
      (addOracleSigma_encode_split
        (addOracleSigma_encode_split
          (addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split)
          singleOracleSigma_encode_split)
        singleOracleSigma_encode_split)
      singleOracleSigma_encode_split)
    singleOracleSigma_encode_split q a

theorem fig8G_sigma_split {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (q : (Fig8G Pt ℓ).Domain) (a : (Fig8G Pt ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := Fig8G Pt ℓ) q).encode a :=
  addOracleSigma_encode_split
    (addOracleSigma_encode_split
      (addOracleSigma_encode_split
        (addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split)
        singleOracleSigma_encode_split)
      singleOracleSigma_encode_split)
    singleOracleSigma_encode_split q a

theorem fig8DFG_sigma_split {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (q : (Fig8DFG Pt ℓ).Domain) (a : (Fig8DFG Pt ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) q).encode a :=
  addOracleSigma_encode_split
    (addOracleSigma_encode_split
      (addOracleSigma_encode_split
        (addOracleSigma_encode_split
          (addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split)
          singleOracleSigma_encode_split)
        singleOracleSigma_encode_split)
      singleOracleSigma_encode_split)
    singleOracleSigma_encode_split q a

/-- Concrete macro-free `QueryCode` for `ckaTargetIface` (`CkaG Pt`) over `SessLayPt`. -/
@[expose] def ckaSessQueryCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  mkSessQueryCodeOfChal (ckaWireBij ℓ Pt) w hw0 cap
    (mkNativeChalQueryCode (ckaWireBij ℓ Pt) ckaCod_adm w hw0 cap
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]))

/-- **Closed `QueryCodeOKOn` for `ckaSessQueryCode`** under `RAMMacros.none` (`ptBitsOf Pt`). -/
theorem ckaSessQueryCode_okOn {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (sessWireAnsA (ckaWireBij ℓ Pt) cap) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
      (reSampQC f (ckaSessQueryCode w hw0 cap)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_okOn hw0 hcap hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) _ M fun g₀ => ?_
  refine PrimOKC.mono_time
    (sessTag_primOKC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hPt (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split
      (ckaWireBij ℓ Pt) M (.inr (.inr g₀)) (ckaCod_adm g₀) (by cases g₀ <;> rfl)
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  rcases g₀ with _ | _ | _ | _ | _
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .send) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .sendBad) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .chall) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .receive) _ y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.sLay_opt_map_layEnc
      (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV (sLay_ckaSt_layEnc _) y).symm

/-- Concrete macro-free `QueryCode` for `prngTargetIface` (`PrngG Pt`) over `SessLayPt`. -/
@[expose] def prngSessQueryCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  mkSessQueryCodeOfChal (prngWireBij ℓ Pt) w hw0 cap
    (mkNativeChalQueryCode (prngWireBij ℓ Pt) prngCod_adm w hw0 cap
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]))

/-- **Closed `QueryCodeOKOn` for `prngSessQueryCode`** under `RAMMacros.none` (`ptBitsOf Pt`). -/
theorem prngSessQueryCode_okOn {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (sessWireAnsA (prngWireBij ℓ Pt) cap) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
      (reSampQC f (prngSessQueryCode w hw0 cap)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_okOn hw0 hcap hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) _ M fun g₀ => ?_
  refine PrimOKC.mono_time
    (sessTag_primOKC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
      prngG_sigma_split (prngWireBij ℓ Pt) M (.inr (.inr g₀)) (prngCod_adm g₀) (by cases g₀ <;> rfl)
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  rcases g₀ with _ | _ | _ | _
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .process) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrng) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrf) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .corr) _ y).symm


/-- Named challenger-only `PrimOKC` hypothesis bundle for intermediate games (`FsG`, `Fig8G`,
`Fig8DFG`) whose challenger codomains contain `.nat` counter leaves or `.cr`'s `PartyState`
map (`vR`). All 32 primitive tags (`SessOp` + `.samplePt`) are already discharged by
`mkSessQueryCodeOfChal_okOn_at`.

### Satisfiability at word size `w = 64` (`RAMMacros.none`)
On `FsG`, `Fig8G` (`.tr`, `.ch`, `.dl`, `.ij`), and `Fig8DFG` (`.tr`, `.ch`, `.dl`, `.ij`, `.df`),
queries serialize via `fsaeadHeaderChalSer` / `fig8SmChalSer` / `fig8SmDFChalSer` and answers
deserialize via saturating `ndes` on `sLayPt` (proved via clamped-`.nat` `F_query` against the
`ValFitsW`-relativized answer predicate); on `.cr` of `Fig8G` / `Fig8DFG`, `PartyState.vR`
deserializes `[vR 0, …, vR tcur]` via `ndes` on `.list (.opt fsRecvStT)` and populates a DSL
`.tbl` via `tset`. -/
structure ChalTargetPrimOK {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalQC : QueryCode I) (M : RAMMacros) : Prop where
  chal_ok : ∀ g₀ : I.Tag,
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)

end NativeQuery

/-! ## 4. Concrete `sessBaseSampCode`, `sessBaseExtCodeC`, `SessRedParams`, and `RedGenOK1` -/

section AssembleRedGen

/-- Concrete macro-free `SampCode` on `sessBaseIface` whose `reSampEC` image over `sessReSampFn`
is definitionally `atomicSampCodeR w hw0 rfl`. -/
@[expose] def sessBaseSampCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : ℕ) (hw0 : 0 < w) :
    SampCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let scR : SampCode
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) :=
    atomicSampCodeR w hw0 rfl
  { gS := scR.gS
    lS := scR.lS
    rS := scR.rS
    XS := scR.XS }

theorem sessBaseSampCode_W {ℓ N w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    (hN1 : 1 ≤ N) (hcap : wordCap w ≤ N) (hn : 512 ≤ N) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    SampW (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) N
      (atomicSampCodeR w hw0 rfl) :=
  atomicSampCodeR_W hw0 hN1 hcap hn rfl

theorem sessBaseSampCode_L {ℓ C_L w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw35 : 35 ≤ w) (hC : 75 ≤ C_L) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    SampL (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) C_L
      (atomicSampCodeR w hw0 rfl) :=
  atomicSampCodeR_L hw35 hC rfl

theorem sessBaseSampCode_R {ℓ C_R w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (hC : 3 ≤ C_R) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    SampR (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) C_R
      (atomicSampCodeR w hw0 rfl) :=
  atomicSampCodeR_R hw0 hC rfl

/-- Concrete macro-free `ExtCodeC` on `sessBaseIface` combining `sessBaseSampCode`, `qc`, and
`concreteCompMapCfmCode`. -/
@[expose] def sessBaseExtCodeC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  asmExtCodeC (sessBaseSampCode w hw0) qc concreteCompMapCfmCode

/-- `reSampEC` of `sessBaseExtCodeC` is **definitionally** `asmExtCodeC (atomicSampCodeR w hw0 rfl) …`. -/
theorem reSampEC_sessBaseExtCodeC_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    reSampEC f (sessBaseExtCodeC w hw0 qc) =
      asmExtCodeC
        (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        (atomicSampCodeR w hw0 rfl)
        ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩
        concreteCompMapCfmCode := rfl

/-- Op- and tag-relativized `compileComp` correctness taking `hExpr` directly (avoiding `ExtOKOn`'s
unrelativized operand quantification across `Ops.sum`). -/
theorem asmCompileComp_ok_exprOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps P cm) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hO hU
  induction hX with
  | ret e X h =>
      intro hO _
      obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
      refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
        CompOKG_ret e (ok p offs dst room o hr hblk)⟩
      have := hb ρ; have := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
      intro hO hU
      exact genC_bind c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
      intro hO hU
      exact (genC_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
      intro hO hU
      exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)
        (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
      intro hO hU
      exact (genC_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)
        (by omega)).mono_X h
  | sample s e X h =>
      intro hO _
      exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
      intro hO hU
      exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
      intro hO hU
      exact (genC_iter n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
      intro hO hU
      exact (genC_findM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
      intro hO hU
      exact (genC_anyM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
      intro hO hU
      exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
      intro hO hU
      exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU)
        (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
      intro hO hU
      exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY
        (by omega)).mono_X h

/-- Op- and tag-relativized `RedGenOK1` for `asmExtCodeC sc qc mc` from `hExpr`. -/
theorem gen_of_asmOn_exprOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hO : RedOps P R) (hU : RedQueriesIn U R) (hB : 28 ≤ B) :
    RedGenOK1 B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_exprOn E sc qc mc U hExpr hsc hqc hmc hB hX hO.1 hU.init
  handle hX := asmCompileComp_ok_exprOn E sc qc mc U hExpr hsc hqc hmc hB hX hO.2.1 hU.handle
  finish hX := asmCompileComp_ok_exprOn E sc qc mc U hExpr hsc hqc hmc hB hX hO.2.2 hU.finish

/-- Concrete `SessRedParams` at `B = 35` built from `sessPureExtCode`, `sessBaseExtCodeC`, and `rc`. -/
@[expose] def mkSessRedParams {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (rc : RedCode) :
    SessRedParams ℓ Pt W C K Dh encPt encT decT lam I where
  B := 35
  E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  EC := sessBaseExtCodeC w hw0 qc
  rc := rc

/-- **Master `RedGenOK1` theorem at `B = 35`, `RAMMacros.none`** (`64 ≤ w ≤ 192`): discharges pure
ops (`sessPureExtCode`), multi-word coin samplers (`atomicSampCodeR_ok35'`), and monadic list loops
(`concreteCompMapCfmCode_ok`) for any `sessBaseIface` reduction with `QueryCodeOKOn U`. -/
theorem sessRedGenOK1_of_queryCodeOKOn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessUnliftedOpB o = true) R)
    (hU : RedQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))
      U
      (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)))
    (hqc :
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w (by omega) hI
      @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) A 35 U
        ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 qc))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  intro hw0 f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact gen_of_asmOn_exprOn
    (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (atomicSampCodeR (I := J_re) w hw0 rfl)
    ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩
    concreteCompMapCfmCode
    U
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (fun e he => compileExpr_sessPureExtCode_ok hw64 (by omega) (by omega) RAMMacros.none e he)
    (atomicSampCodeR_ok35' (I := J_re) A hw64 rfl)
    hqc
    (concreteCompMapCfmCode_ok (by omega))
    (reSamp_liftSessBaseRed_redOps f hOps)
    hU
    (by omega)

/-- **Closed `RedGenOK1` at `B = 35`, `RAMMacros.none` (`64 ≤ w ≤ 192`) for ANY `atomicFig8Ops`
reduction targeting `ckaTargetIface` (`CkaG Pt`)** — covers all 6 CKA reductions in
`Fig8CostedReds` (`redCKAAuth`, `redCKAPriv`, `redCKAPrivU`) and `OuterDF` (`B_cka`, `B_cka_u`)
with zero open code-generation hypotheses! -/
theorem fig8RedGenOK1_cka {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (sessWireAnsA (ckaWireBij ℓ Pt) cap)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode w hw0 cap)))
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (ckaWireBij ℓ Pt)
    (ckaSessQueryCode w hw0 cap)
    (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (ckaSessQueryCode_okOn hw0 hcap hLawfulPt hPt RAMMacros.none)

/-- **Closed `RedGenOK1` at `B = 35`, `RAMMacros.none` (`64 ≤ w ≤ 192`) for ANY `atomicFig8Ops`
reduction targeting `prngTargetIface` (`PrngG Pt`)** — covers all 6 PRNG reductions in
`Fig8CostedReds` (`redPRNGAuth`, `redPRNGPriv`) and `OuterDF` (`B_prng`, `B_prng_u`)
with zero open code-generation hypotheses! -/
theorem fig8RedGenOK1_prng {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessWireAnsA (prngWireBij ℓ Pt) cap)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode w hw0 cap)))
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (prngWireBij ℓ Pt)
    (prngSessQueryCode w hw0 cap)
    (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (prngSessQueryCode_okOn hw0 hcap hLawfulPt hPt RAMMacros.none)


end AssembleRedGen

end Computational.Proofs.WordRAM.Session.Fig8ExtCode
