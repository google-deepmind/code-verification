/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import statements use fsPadIface/fsCoinPadIfaceR/wireOtccaTargetIfaceR/wireOtccaSurjR/fsSampFn
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import statements use IsInlOp/compEMF/compMFOpB/InlineTbl
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import statements use RedQueriesIn/QueryCodeOKOn/asmExtCodeC
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import statements use RedQueriesIn2/RedGenOK
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import statements use atomicSampCodeR/atomicBaseRand
public import Computational.Proofs.WordRAM.Compile.QueryGN  -- proof-setup: allow-public-import statements use codeQueryN/DesFOKN
public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase  -- proof-setup: allow-public-import statements use PureMacroBundle/compilePureExpr/compilePureComp/compilePureRed/compilePureTwoStageRed
public import Computational.Proofs.WordRAM.Compile.UnifSamp  -- proof-setup: allow-public-import statements use wordCap
public import Computational.Proofs.WordRAM.Compile.UnifSampRand  -- proof-setup: allow-public-import statements use unifSamplersR
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Session.FsAssembly
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs

/-!
# Macro-free `ExtCode` / `SampCode` / `RedOps` and site-relativized `RedGenOK1` for FS (`FsExtCode`)

Untrusted, proofs only. Closes the pure-operator, sampler, and `lWireRed` 66-byte query-retract
compiler obligations across all 9 reductions of `fsCostedRedsInst`:

1. **`ExtCode.sumInl` and macro-free `fsEMF0` / `fsEMF` (§1)**:
   * Lifts any `E₁ : ExtCode O₁` to `ExtCode (Ops.sum O₁ O₂)` (`ExtCode.sumInl`), transferring
     `ExtOKOn P₁` (`compileExpr_sumInl_okOn`), `OpTableOKSize`, `ExtR`, `ExtL`, and `ExtWOp` onto
     `Sum.elim P₁ (fun _ => False)` with zero changes to the reduction's `Ops` signature.
   * `fsEMF0 ℓ Pt C encT w := ExtCode.sumInl _ (compEMF ℓ Pt w)` covers every `compMFOpB` pure op
     under `RAMMacros.none` (including **all** pure ops of `lWireRed` unconditionally today).
   * `fsEMF ℓ Pt C encT w sigParseTbl` extends `compMFTbl` with an `InlineTbl` slot for the single
     remaining pure op `.signalMsgParse`, covering `fsOpB` (`compMFOpB o || decide (o = .signalMsgParse)`)
     under `RAMMacros.none`.
2. **Unconditional `RedOps` / `Red2Ops` for all 9 lifted re-sampled FS reductions (§2)**:
   * Generic `PureMacroBundle` structural operator preservation (`exprOps_compilePureExpr`,
     `compOps_compilePureComp`, `redOps_compilePureRed`, `red2Ops_compilePureTwoStageRed`).
   * Discharges `RedOps fsOpB` / `Red2Ops fsOpB` unconditionally for all 9 fields of
     `fsCostedRedsInst` after `reSampR`/`reSampR2` and `fsLiftRest1`/`fsLiftRest2`/`fsLiftCoin2R`,
     plus the stronger `.signalMsgParse`-free `RedOps fsOpB0` for `lWireRed`.
3. **Macro-free `SampCode` (`fsAdvSampCode`, `fsCoinSampCode`) (§3)**:
   * Discharges `SampCodeOK` at `B = 35` (`64 ≤ w`, `RAMMacros.none`), `SampW`, `SampL`, and
     `SampR` on all padded re-sampled FS interfaces via `UnifSampRandAtomic.atomicSampCodeR`.
4. **Site-relativized `PrimOKCOn` / `CompSafeAt` and `lWireRed` 66-byte `lIds` retract (§4)**:
   * `wireOtccaTargetIface` applies `fitBytesN 66` to `ad : B 66`, so global `QueryCodeOKOn` is
     unsatisfiable (`ad = []` decodes back as `0^66 ≠ []`).
   * `PrimOKCOn`, `CompOKG_bind_gsupp`, `genC_bind_queryOn`, and `CompSafeAt` refine `.query`
     compilation to values `x` actually produced at the call site (`x ∈ gsupp I A (wireEval c ρ)`).
   * Proves unconditionally (`lWireAd66_decode_encode`, `lWireRedR_safeAt`, `lWireRedR_gen`) that
     lifted re-sampled `lWireRed` only ever queries `wireOtccaTargetIfaceR` on 66-byte `lIds`
     payloads, where `BitCodec.decode ∘ BitCodec.encode = some (·, [])` holds on the nose, yielding
     exact `CompileSim.RedGenOK1 35` under `RAMMacros.none` with `fsEMF0`!
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SessPrimArgs SlotG WireG)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros RAMProgram packBits
  wordBits wordsFor writeWords)
open ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface
  OTCCATag Ops Sig TwoStageCostedReduction Ty Var atomicFsOps atomicPureOps atomicSig liftRen)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst
  fsLSaltRedAtomic fsLWireRedAtomic fsMultiRedAtomic fsMultiRedAuthAtomic fsPrgRedAuthAtomic
  fsPrgRedZeroAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic hybOpMacro
  lSaltMacroBundle lWireMacroBundle multiMacroBundle prgZeroMacroBundle pubMacroBundle
  slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compilePureComp
  compilePureExpr compilePureRed compilePureTwoStageRed compWkTop1 mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLctExpr eqLpubExpr
  eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr fitPlainExpr
  idKeyLitExpr lHeaderExpr lIdsExpr lIdsExpr_eval lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr
  optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed TEmbed.mid WireBij guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov fsCover padPrimBij padRest
  padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost FramePre.mono_head Mid pre_of_mid
  straight_det)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB exprOps_of_exprOpsB
  redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (CompOKG.congr PrimOKC codePrim eq_of_mem_gsupp_ret
  genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extL compEMF_extOKOn_opB
  compEMF_extR compEMF_extWOp compEMF_opTableOKSize compLitK compMFOpB compMFOpB_covers compMFTbl
  compMFTbl_OK compOpW compSz)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeLet
  compileExpr exprExtra exprLen exprReq gen_leaf)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  SampCode SampCodeOK SampL SampR SampW asmExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Slots ValFitsW
  exprFitsW guardRun gsupp numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_inlR
  compOps_liftC compOps_renameM exprOps_liftE exprOps_renameM queriesIn_liftC queriesIn_liftE
  red2Ops_inlRed2 red2Ops_liftRed2 redOps_inlRed redOps_liftRed)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPost TailPre aEnc envHead envHead_cons
  framePre_head guardRun_queryThen mem_gsupp_query qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe
  queryCfg_regs_ne queryCfg_regs_outLen regD regQ runIn_none_of_block unpackWords_writeWords_take
  wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  queryTailN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG CompOKGAt CompOKG_ret JSpec
  gsupp_bind gsupp_ret guardRun_obind guardRun_pure map_fst_obind map_obind obind_map
  obind_pure_comp wireEvalA_bind wireEvalA_ret)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bindModel bind_keyC bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length varSlot
  ExprOK_var)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_L atomicSampCodeR_R atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp exprOps_exprUnInl exprUnInl
  exprUnInl_cost exprUnInl_eval)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (mem_support_obind obind obind_congr obind_pure_some
  runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest1 fsLiftRest2 fsPadIface
  fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinPadIfaceR fsLiftCoin2R
 fsSampFn fsaeadPubTargetIfaceR saltPrfTargetIfaceR slotOtccaTargetIfaceR wireOtccaSurjR
 wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsWireSurj (lIds_toList_length wireOtccaSurj
  wireOtccaSurj_ofQ_toQ)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)

namespace Computational.Proofs.WordRAM.Session.FsExtCode

/-! ## 1. `ExtCode.sumInl` and macro-free `fsEMF0` / `fsEMF` -/

section SumInl

variable {S : Sig} {O₁ O₂ : Ops S}

/-- Lift `E₁ : ExtCode O₁` to `Ops.sum O₁ O₂`, with a zero-instruction placeholder on `.inr`. -/
@[expose] def ExtCode.sumInl (O₂ : Ops S) (E₁ : ExtCode O₁) : ExtCode (Ops.sum O₁ O₂) where
  findB := E₁.findB
  findBLen := E₁.findBLen
  findBReq := E₁.findBReq
  anyB := E₁.anyB
  anyBLen := E₁.anyBLen
  anyBReq := E₁.anyBReq
  mapB := E₁.mapB
  mapBLen := E₁.mapBLen
  mapBReq := E₁.mapBReq
  foldrB := E₁.foldrB
  foldrBLen := E₁.foldrBLen
  foldrBReq := E₁.foldrBReq
  op
    | .inl o => E₁.op o
    | .inr _ => fun _ _ _ _ _ => []
  opLen
    | .inl o => E₁.opLen o
    | .inr _ => fun _ => 0
  opReq
    | .inl o => E₁.opReq o
    | .inr _ => fun _ => 0
  opX
    | .inl o => E₁.opX o
    | .inr _ => fun _ => 0

theorem exprOps_isInlOp_of_sumElim {P₁ : O₁.Op → Prop} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) :
    ExprOps IsInlOp e :=
  ExprOps.mono (fun o ho => by rcases o with _ | _ <;> [rfl; exact ho.elim]) e he

theorem exprLen_sumInl_eq (E₁ : ExtCode O₁) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) :
    exprLen (ExtCode.sumInl O₂ E₁) e = exprLen E₁ (exprUnInl e h) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · exact congrArg (E₁.opLen o₁) (ih h.2)
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    simp only [exprUnInl, exprLen, ih h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    simp only [exprUnInl, exprLen, iha h.1, ihb h.2]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    dsimp only [exprUnInl, exprLen]
    rw [ihl h.1, ihp h.2]
    rfl
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    simp only [exprUnInl, exprLen, ihc h.1, iha h.2.1, ihb h.2.2]
  | foldrB _ _ _ _ ihl ihz ihf =>
    dsimp only [exprUnInl, exprLen]
    rw [ihl h.1, ihz h.2.1, ihf h.2.2]
    rfl

theorem compileExpr_sumInl_eq (w : Nat) (E₁ : ExtCode O₁) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) :
    compileExpr w (ExtCode.sumInl O₂ E₁) e = compileExpr w E₁ (exprUnInl e h) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · dsimp only [exprUnInl, compileExpr]
      rw [ih h.2, exprLen_sumInl_eq E₁ a h.2]
      rfl
    · exact nomatch h.1
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih | tconst a ih =>
    simp only [exprUnInl, compileExpr, ih h, exprLen_sumInl_eq E₁ a h]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
    simp only [exprUnInl, compileExpr, iha h.1, ihb h.2, exprLen_sumInl_eq E₁ a h.1,
      exprLen_sumInl_eq E₁ b h.2]
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    dsimp only [exprUnInl, compileExpr]
    rw [ihl h.1, ihp h.2, exprLen_sumInl_eq E₁ l h.1, exprLen_sumInl_eq E₁ p h.2]
    rfl
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [exprUnInl, compileExpr, ihc h.1, iha h.2.1, ihb h.2.2,
      exprLen_sumInl_eq E₁ c h.1, exprLen_sumInl_eq E₁ a h.2.1, exprLen_sumInl_eq E₁ b h.2.2]
  | foldrB K l z f ihl ihz ihf =>
    dsimp only [exprUnInl, compileExpr]
    rw [ihl h.1, ihz h.2.1, ihf h.2.2, exprLen_sumInl_eq E₁ l h.1, exprLen_sumInl_eq E₁ z h.2.1,
      exprLen_sumInl_eq E₁ f h.2.2]
    rfl

theorem exprReq_sumInl_eq (E₁ : ExtCode O₁) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) :
    exprReq (ExtCode.sumInl O₂ E₁) e = exprReq E₁ (exprUnInl e h) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · exact congrArg (E₁.opReq o₁) (ih h.2)
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    simp only [exprUnInl, exprReq, ih h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    simp only [exprUnInl, exprReq, iha h.1, ihb h.2]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    dsimp only [exprUnInl, exprReq]
    rw [ihl h.1, ihp h.2]
    rfl
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    simp only [exprUnInl, exprReq, ihc h.1, iha h.2.1, ihb h.2.2]
  | foldrB _ _ _ _ ihl ihz ihf =>
    dsimp only [exprUnInl, exprReq]
    rw [ihl h.1, ihz h.2.1, ihf h.2.2]
    rfl

theorem exprExtra_sumInl_eq (E₁ : ExtCode O₁) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (ρ : Env Γ) :
    exprExtra (ExtCode.sumInl O₂ E₁) e ρ = exprExtra E₁ (exprUnInl e h) ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · change exprExtra (ExtCode.sumInl O₂ E₁) a ρ + E₁.opX o₁ (a.eval ρ) =
        exprExtra E₁ (exprUnInl a h.2) ρ + E₁.opX o₁ ((exprUnInl a h.2).eval ρ)
      rw [ih h.2 ρ, exprUnInl_eval a h.2 ρ]
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    simp only [exprUnInl, exprExtra, ih h ρ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [exprUnInl, exprExtra, iha h.1 ρ, ihb h.2 ρ]
  | letE a _ iha ihb =>
    simp only [exprUnInl, exprExtra, iha h.1 ρ, exprUnInl_eval a h.1 ρ, ihb h.2]
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    simp only [exprUnInl, exprExtra, ihl h.1 ρ, exprUnInl_eval l h.1 ρ]
    congr 1; congr 1; funext x; exact ihp h.2 (.cons x ρ)
  | ite _ _ _ ihc iha ihb =>
    simp only [exprUnInl, exprExtra, ihc h.1 ρ, iha h.2.1 ρ, ihb h.2.2 ρ]
  | caseOpt c _ _ ihc iha ihb =>
    simp only [exprUnInl, exprExtra, ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ with
    | none => exact congrArg (exprExtra E₁ (exprUnInl c h.1) ρ + ·) (iha h.2.1 ρ)
    | some x => exact congrArg (exprExtra E₁ (exprUnInl c h.1) ρ + ·) (ihb h.2.2 (.cons x ρ))
  | caseSum c _ _ ihc iha ihb =>
    simp only [exprUnInl, exprExtra, ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ with
    | inl x => exact congrArg (exprExtra E₁ (exprUnInl c h.1) ρ + ·) (iha h.2.1 (.cons x ρ))
    | inr y => exact congrArg (exprExtra E₁ (exprUnInl c h.1) ρ + ·) (ihb h.2.2 (.cons y ρ))
  | foldrB _ l z f ihl ihz ihf =>
    simp only [exprUnInl, exprExtra, ihl h.1 ρ, ihz h.2.1 ρ, exprUnInl_eval l h.1 ρ,
      exprUnInl_eval z h.2.1 ρ]
    congr 1
    have hf1 : (fun x acc => (exprUnInl f h.2.2).eval (.cons x (.cons acc ρ))) =
        (fun x acc => f.eval (.cons x (.cons acc ρ))) := by
      funext x acc; exact exprUnInl_eval f h.2.2 (.cons x (.cons acc ρ))
    have hf2 : (fun x acc => exprExtra (ExtCode.sumInl O₂ E₁) f (.cons x (.cons acc ρ))) =
        (fun x acc => exprExtra E₁ (exprUnInl f h.2.2) (.cons x (.cons acc ρ))) := by
      funext x acc; exact ihf h.2.2 (.cons x (.cons acc ρ))
    rw [hf1, hf2]
  | tset _ _ _ ihm ihi iha =>
    simp only [exprUnInl, exprExtra, ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

theorem exprFitsW_exprUnInl {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e)
    (ρ : Env Γ) :
    exprFitsW w enc (exprUnInl e h) ρ ↔ exprFitsW w enc e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · change (exprFitsW w enc (exprUnInl a h.2) ρ ∧
          ValFitsW w enc (O₁.cod o₁) (O₁.eval o₁ ((exprUnInl a h.2).eval ρ)) ∧
          Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
            (O₁.ioW o₁ ((exprUnInl a h.2).eval ρ) + 1))) ↔
        (exprFitsW w enc a ρ ∧
          ValFitsW w enc (O₁.cod o₁) (O₁.eval o₁ (a.eval ρ)) ∧
          Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
            (O₁.ioW o₁ (a.eval ρ) + 1)))
      rw [ih h.2 ρ, exprUnInl_eval a h.2 ρ]
    · exact nomatch h.1
  | mulK _ a ih =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ih h ρ, exprUnInl_eval a h ρ]
  | divK _ _ ih | modK _ _ ih =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ih h ρ]
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih h ρ
  | add a b iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, ihb h.2 ρ, exprUnInl_eval a h.1 ρ, exprUnInl_eval b h.2 ρ]
  | cons _ l iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, ihb h.2 ρ, exprUnInl_eval l h.2 ρ]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb | appendL _ _ _ iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, ihb h.2 ρ]
  | letE a _ iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, exprUnInl_eval a h.1 ρ, ihb h.2 (.cons (a.eval ρ) ρ)]
  | ite c _ _ ihc iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ
    · exact and_congr_right fun _ => ihb h.2.2 ρ
    · exact and_congr_right fun _ => iha h.2.1 ρ
  | caseOpt c _ _ ihc iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ with
    | none => exact and_congr_right fun _ => iha h.2.1 ρ
    | some x => exact and_congr_right fun _ => ihb h.2.2 (.cons x ρ)
  | caseSum c _ _ ihc iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ with
    | inl x => exact and_congr_right fun _ => iha h.2.1 (.cons x ρ)
    | inr y => exact and_congr_right fun _ => ihb h.2.2 (.cons y ρ)
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihl h.1 ρ, exprUnInl_eval l h.1 ρ]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun x _ => ihp h.2 (.cons x ρ)
  | foldrB _ l z f ihl ihz ihf =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihl h.1 ρ, ihz h.2.1 ρ, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ]
    have hf1 : (fun x acc => (exprUnInl f h.2.2).eval (.cons x (.cons acc ρ))) =
        (fun x acc => f.eval (.cons x (.cons acc ρ))) := by
      funext x acc; exact exprUnInl_eval f h.2.2 (.cons x (.cons acc ρ))
    rw [hf1]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun _ => forall_congr' fun _ =>
      imp_congr_right fun _ => ihf h.2.2 _
  | tset _ _ _ ihm ihi iha =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

/-- **Expression-compiler correctness on `ExtCode.sumInl O₂ E₁`** from `ExtOKOn P₁` on `E₁`. -/
theorem compileExpr_sumInl_okOn {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (hE₁ : ExtOKOn P₁ w M enc B E₁) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) :
    GenOK w M enc B (compileExpr w (ExtCode.sumInl O₂ E₁) e)
      (exprLen (ExtCode.sumInl O₂ E₁) e) (exprReq (ExtCode.sumInl O₂ E₁) e)
      (exprExtra (ExtCode.sumInl O₂ E₁) e) e := by
  have hinl : ExprOps IsInlOp e := exprOps_isInlOp_of_sumElim e he
  have he₁ : ExprOps P₁ (exprUnInl e hinl) := exprOps_exprUnInl e hinl he
  obtain ⟨hl, time, hb, hok⟩ := compileExpr_okOn (M := M) (enc := enc) E₁ hE₁ hB hw _ he₁
  rw [compileExpr_sumInl_eq w E₁ e hinl, exprLen_sumInl_eq E₁ e hinl,
    exprReq_sumInl_eq E₁ e hinl]
  refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk ρ hb' ι spec _ _ => ?_⟩
  · rw [exprExtra_sumInl_eq E₁ e hinl ρ, ← exprUnInl_cost e hinl]
    exact hb ρ
  · obtain ⟨g, hg⟩ := hok p offs dst room o hr hblk ρ hb' (spec := spec)
    refine ⟨g, hg.mono
      (fun c ⟨hpc, hfp, hfw⟩ => ⟨hpc, hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩)
      (fun c c' _ hp => ?_) le_rfl⟩
    rw [exprUnInl_eval e hinl ρ] at hp
    exact hp

/-- `ExtR` transfers across `ExtCode.sumInl`. -/
theorem sumInl_extR {C : Nat} {E₁ : ExtCode O₁} (h : ExtR C E₁) :
    ExtR C (ExtCode.sumInl O₂ E₁) where
  findB := h.findB
  anyB := h.anyB
  mapB := h.mapB
  foldrB := h.foldrB
  op
    | .inl o, ra => h.op o ra
    | .inr _, _ => Nat.zero_le _

/-- `ExtL` transfers across `ExtCode.sumInl`. -/
theorem sumInl_extL {C : Nat} {E₁ : ExtCode O₁} (h : ExtL C E₁) :
    ExtL C (ExtCode.sumInl O₂ E₁) where
  findB := h.findB
  anyB := h.anyB
  mapB := h.mapB
  foldrB := h.foldrB
  op
    | .inl o, la => h.op o la
    | .inr _, _ => Nat.zero_le _

/-- `ExtWOp` transfers across `ExtCode.sumInl`. -/
theorem sumInl_extWOp {N : Nat} {W₁ : O₁.Op → Nat} {E₁ : ExtCode O₁} (h : ExtWOp N W₁ E₁) :
    ExtWOp N (Sum.elim W₁ (fun _ => 0)) (ExtCode.sumInl O₂ E₁) where
  findB := h.findB
  anyB := h.anyB
  mapB := h.mapB
  foldrB := h.foldrB
  op
    | .inl o, ga, la, ra, La, hA => h.op o ga la ra La hA
    | .inr _, _, _, _, La, _ => by
      intro _ _ _ _ _ _
      exact ⟨rfl, Nat.zero_le _⟩

end SumInl

section FsTables

/-- Pure-operator predicate for all 9 FS reductions: `compMFOpB` plus `.signalMsgParse`. -/
@[expose] def fsPureOpB : AtomicPureOp → Bool
  | .signalMsgParse => true
  | o => compMFOpB o

private theorem compMFOpB_imp_fsPureOpB (o : AtomicPureOp) (h : compMFOpB o = true) :
    fsPureOpB o = true := by
  cases o <;> first | rfl | exact h

/-- Post-lift `atomicFsOps` predicate covered by `compMFTbl` alone (no `.signalMsgParse`). -/
@[expose] def fsOpB0 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → Prop :=
  Sum.elim (fun o => compMFOpB o = true) (fun _ => False)

/-- Post-lift `atomicFsOps` predicate for all 9 FS reductions (`fsPureOpB` on `.inl`). -/
@[expose] def fsOpB {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → Prop :=
  Sum.elim (fun o => fsPureOpB o = true) (fun _ => False)

theorem fsOpB0_imp_fsOpB {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsOpB0 o) : fsOpB o := by
  rcases o with o₁ | _
  · exact compMFOpB_imp_fsPureOpB o₁ h
  · exact h

/-- Concrete macro-free `ExtCode (atomicFsOps ℓ Pt C encT)` built from `CompMFTable.compEMF` alone
(already covers `lWireRed` unconditionally under `RAMMacros.none`). -/
@[expose] def fsEMF0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) : ExtCode (atomicFsOps ℓ Pt C encT) :=
  ExtCode.sumInl _ (compEMF ℓ Pt w)

/-- Concrete macro-free `ExtCode (atomicFsOps ℓ Pt C encT)` extending `compMFTbl` with an inline
table slot `sigParseTbl` for `.signalMsgParse`. -/
@[expose] def fsEMF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (sigParseTbl : InlineTbl (atomicPureOps ℓ Pt)) : ExtCode (atomicFsOps ℓ Pt C encT) :=
  ExtCode.sumInl _ (inlineE ((compMFTbl ℓ Pt w).orElse sigParseTbl))

theorem fsPureMFTbl_extOKOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w B : ℕ) (hw : 64 ≤ w)
    (hB : 28 ≤ B) (M : RAMMacros) (sigParseTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : sigParseTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : sigParseTbl.Covers .signalMsgParse) :
    ExtOKOn (fun o => fsPureOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse sigParseTbl)) := by
  have h := inlineE_extOKOn ((compMFTbl ℓ Pt w).orElse sigParseTbl) hB
    (InlineTbl.orElse_OK (compMFTbl_OK ℓ Pt w B hw) hOK) (M := M)
  refine
    { findB_ok := h.findB_ok
      anyB_ok := h.anyB_ok
      mapB_ok := h.mapB_ok
      foldrB_ok := h.foldrB_ok
      op_ok := fun o a ga la ra Xa hp ha => h.op_ok o a ga la ra Xa ?_ ha }
  cases o with
  | signalMsgParse => exact InlineTbl.orElse_covers (Or.inr hCov)
  | _ => exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw _ hp))

theorem fsEMF0_opTableOKSize (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 64 ≤ w) :
    OpTableOKSize (fsEMF0 ℓ Pt C encT w).opX
      (Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False)) 1377 1377
      (fun o => match o with | .inl o₁ => compSz ℓ Pt w o₁ | .inr _ => fun _ => 0) := by
  rintro (o₁ | _) ho x
  · exact compEMF_opTableOKSize ℓ Pt w hw o₁ ho x
  · exact ho.elim

theorem fsEMF0_extR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 64 ≤ w) : ExtR 7 (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extR (compEMF_extR ℓ Pt w hw)

theorem fsEMF0_extL (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 64 ≤ w) {C_L : ℕ} (hC : 4225 ≤ C_L) : ExtL C_L (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extL (compEMF_extL ℓ Pt w hw hC)

theorem fsEMF0_extWOp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 64 ≤ w) {N : ℕ} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (Sum.elim (compOpW ℓ Pt) (fun _ => 0)) (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extWOp (compEMF_extWOp ℓ Pt w hw hN hwN)

end FsTables

/-! ## 2. Unconditional `RedOps` / `Red2Ops` for all 9 lifted re-sampled FS reductions -/

section PureMacroOps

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
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b
  | _, _, .tset c a b => ⟨exprOps_true c, exprOps_true a, exprOps_true b⟩

private theorem compOps_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun _ => True) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_true e
  | _, _, .bind c k => ⟨compOps_true c, compOps_true k⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    ⟨exprOps_true b, compOps_true c, compOps_true d⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    ⟨exprOps_true e, compOps_true b⟩
  | _, _, .consumeFirstM _ l p mk => ⟨exprOps_true l, compOps_true p, exprOps_true mk⟩
  | _, _, .foldM _ l z f => ⟨exprOps_true l, exprOps_true z, compOps_true f⟩

theorem exprOps_compilePureExpr_on {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {P₁ : O₁.Op → Prop} {P₂ : O₂.Op → Prop}
    (hOp : ∀ o, P₁ o → ExprOps P₂ (M.opMacro o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps P₁ e → ExprOps P₂ (compilePureExpr M e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => trivial
  | _, _, .op o a, h =>
    ⟨exprOps_compilePureExpr_on M hOp a h.2, (exprOps_renameM (M.opMacro o) _).2 (hOp o h.1)⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
    exprOps_compilePureExpr_on M hOp a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
    ⟨exprOps_compilePureExpr_on M hOp a h.1, exprOps_compilePureExpr_on M hOp b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h =>
    ⟨exprOps_compilePureExpr_on M hOp c h.1, exprOps_compilePureExpr_on M hOp a h.2.1,
      exprOps_compilePureExpr_on M hOp b h.2.2⟩

theorem compOps_compilePureComp_on {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {P₁ : O₁.Op → Prop} {P₂ : O₂.Op → Prop}
    (hOp : ∀ o, P₁ o → ExprOps P₂ (M.opMacro o))
    (hSamp : ∀ s, CompOps P₂ (M.sampMacro s))
    (hQuery : ∀ g, CompOps P₂ (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      CompOps P₁ c → CompOps P₂ (compilePureComp M c)
  | _, _, .ret e, h => exprOps_compilePureExpr_on M hOp e h
  | _, _, .bind c k, h =>
    ⟨compOps_compilePureComp_on M hOp hSamp hQuery c h.1,
      compOps_compilePureComp_on M hOp hSamp hQuery k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
    ⟨exprOps_compilePureExpr_on M hOp b h.1,
      compOps_compilePureComp_on M hOp hSamp hQuery c h.2.1,
      compOps_compilePureComp_on M hOp hSamp hQuery d h.2.2⟩
  | _, _, .sample s e, h =>
    ⟨exprOps_compilePureExpr_on M hOp e h, (compOps_renameM (M.sampMacro s) _).2 (hSamp s)⟩
  | _, _, .query g e, h =>
    ⟨exprOps_compilePureExpr_on M hOp e h, (compOps_renameM (M.queryMacro g) _).2 (hQuery g)⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h =>
    ⟨exprOps_compilePureExpr_on M hOp e h.1,
      compOps_compilePureComp_on M hOp hSamp hQuery body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
    ⟨exprOps_compilePureExpr_on M hOp l h.1,
      compOps_compilePureComp_on M hOp hSamp hQuery p h.2.1,
      exprOps_compilePureExpr_on M hOp mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
    ⟨exprOps_compilePureExpr_on M hOp l h.1, exprOps_compilePureExpr_on M hOp z h.2.1,
      compOps_compilePureComp_on M hOp hSamp hQuery f h.2.2⟩

theorem exprOps_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) : ExprOps P (compilePureExpr M e) :=
  exprOps_compilePureExpr_on M (fun o _ => hOp o) e (exprOps_true e)

theorem compOps_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s))
    (hQuery : ∀ g, CompOps P (M.queryMacro g))
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) : CompOps P (compilePureComp M c) :=
  compOps_compilePureComp_on M (fun o _ => hOp o) hSamp hQuery c (compOps_true c)

theorem redOps_compilePureRed_on {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    {P₁ : O₁.Op → Prop} {P₂ : O₂.Op → Prop}
    (hR₁ : RedOps P₁ R)
    (hOp : ∀ o, P₁ o → ExprOps P₂ (M.opMacro o))
    (hSamp : ∀ s, CompOps P₂ (M.sampMacro s))
    (hQuery : ∀ g, CompOps P₂ (M.queryMacro g)) :
    RedOps P₂ (compilePureRed C₂ M R hQ hR) := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ; subst hR
  exact ⟨compOps_compilePureComp_on M hOp hSamp hQuery R.init hR₁.1,
    compOps_compilePureComp_on M hOp hSamp hQuery R.handle hR₁.2.1,
    compOps_compilePureComp_on M hOp hSamp hQuery R.finish hR₁.2.2⟩

theorem redOps_compilePureRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s))
    (hQuery : ∀ g, CompOps P (M.queryMacro g)) :
    RedOps P (compilePureRed C₂ M R hQ hR) :=
  redOps_compilePureRed_on C₂ M R hQ hR ⟨compOps_true _, compOps_true _, compOps_true _⟩
    (fun o _ => hOp o) hSamp hQuery

theorem red2Ops_compilePureTwoStageRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : TwoStageCostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .unit .unit .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s))
    (hQuery : ∀ g, CompOps P (M.queryMacro g)) :
    Red2Ops P (compilePureTwoStageRed C₂ M R hQ hR) := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ; subst hR
  exact ⟨compOps_compilePureComp M hOp hSamp hQuery R.init,
    compOps_compilePureComp M hOp hSamp hQuery R.handlePre,
    compOps_compilePureComp M hOp hSamp hQuery R.chDone,
    compOps_compilePureComp M hOp hSamp hQuery R.resume,
    compOps_compilePureComp M hOp hSamp hQuery R.handlePost,
    compOps_compilePureComp M hOp hSamp hQuery R.finish⟩

theorem compOps_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c → CompOps P (reSampC f c)
  | _, _, .ret _, h => h
  | _, _, .bind c k, h => ⟨compOps_reSampC f c h.1, compOps_reSampC f k h.2⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h =>
    ⟨h.1, compOps_reSampC f c h.2.1, compOps_reSampC f d h.2.2⟩
  | _, _, .sample _ _, h => h
  | _, _, .query _ _, h => h
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h => ⟨h.1, compOps_reSampC f body h.2⟩
  | _, _, .consumeFirstM _ _ p _, h => ⟨h.1, compOps_reSampC f p h.2.1, h.2.2⟩
  | _, _, .foldM _ _ _ body, h => ⟨h.1, h.2.1, compOps_reSampC f body h.2.2⟩

theorem redOps_reSampR {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (f : SampFn I) {P : O.Op → Prop} (R : CostedReduction O I G Cd rIn aIn aOut out)
    (h : RedOps P R) : RedOps P (reSampR f R) :=
  ⟨compOps_reSampC f R.init h.1, compOps_reSampC f R.handle h.2.1,
    compOps_reSampC f R.finish h.2.2⟩

theorem red2Ops_reSampR2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (f : SampFn I) {P : O.Op → Prop}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (h : Red2Ops P R) :
    Red2Ops P (reSampR2 f R) :=
  ⟨compOps_reSampC f R.init h.1, compOps_reSampC f R.handlePre h.2.1,
    compOps_reSampC f R.chDone h.2.2.1, compOps_reSampC f R.resume h.2.2.2.1,
    compOps_reSampC f R.handlePost h.2.2.2.2.1, compOps_reSampC f R.finish h.2.2.2.2.2⟩

end PureMacroOps

section FsOpsProofs

variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

/-- Pre-lift `atomicFsOps` predicate (`.inr` ops are all tabled by `fsTbl`; `.inl` ops satisfy
`compMFOpB`). -/
@[expose] def fsPreOpB0 : (atomicFsOps ℓ Pt C encT).Op → Prop :=
  Sum.elim (fun o => compMFOpB o = true) (fun _ => True)

/-- Pre-lift `atomicFsOps` predicate (`.inr` ops are all tabled by `fsTbl`; `.inl` ops satisfy
`fsPureOpB`). -/
@[expose] def fsPreOpB : (atomicFsOps ℓ Pt C encT).Op → Prop :=
  Sum.elim (fun o => fsPureOpB o = true) (fun _ => True)

private theorem fsPreOpB0_imp_fsPreOpB (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _
  · exact compMFOpB_imp_fsPureOpB o₁ h
  · trivial

private theorem tblPostOps_fsTblAdv {ιW : Type} (W : OracleSpec ιW)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} : TblPostOps P (fsTblAdv ℓ Pt C encT W) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem tblPostOps_fsTblCoin {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P (fsTblCoin ℓ Pt C encT) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem fsPreOpB_to_liftAdv {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsPreOpB C encT o) :
    (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem fsPreOpB0_to_liftAdv {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsPreOpB0 C encT o) :
    (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB0 o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem fsPreOpB_to_liftCoin (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsPreOpB C encT o) :
    (fsTblCoin ℓ Pt C encT o).isSome = true ∨ fsOpB o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem exprOps_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsPreOpB0 C encT) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    pk.bytes.toList_length]

private theorem exprOps_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    ik.publicKey.bytes.toList_length]

private theorem exprOps_optBytesEq {P : (atomicFsOps ℓ Pt C encT).Op → Prop}
    (hp : P (.inl (.bytesEq 32 32))) {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps P x) (hy : ExprOps P y) :
    ExprOps P (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨hp, trivial, trivial⟩⟩⟩

private theorem exprOps_optPtEq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt)))
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩,
    ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem exprOps_eqLpub {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.lpubT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq (P := fsPreOpB0 C encT) C encT rfl _ _ trivial trivial⟩

private theorem exprOps_eqFig8PubAd {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_optPtEq C encT _ _ trivial trivial,
    exprOps_eqLpub C encT _ _ trivial trivial⟩

private theorem exprOps_eqSlotAd {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqSlotAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_eqFig8PubAd C encT _ _ trivial trivial⟩

private theorem exprOps_eqWireSaltCt {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSaltCtT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

private theorem exprOps_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSaltCtT)
    (hc : ExprOps (fsPreOpB C encT) cV) :
    ExprOps (fsPreOpB C encT) (lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [lPubOfExpr, opPure, opSym, ExprOps]
  refine ⟨hc, ?_⟩
  repeat' first
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_chainGen {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.BV256)
    (hck : ExprOps (fsPreOpB0 C encT) ck) :
    ExprOps (fsPreOpB0 C encT) (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, opPure, opSym, ExprOps]
  refine ⟨hck, ?_⟩
  repeat' first
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_lIds {Γ : List (Ty (atomicSig ℓ Pt))}
    (tE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (ht : ExprOps (fsPreOpB0 C encT) tE) :
    ExprOps (fsPreOpB0 C encT) (lIdsExpr ℓ Pt C encT idOf tE) := by
  refine ⟨⟨ht, trivial⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
  · show compMFOpB (.bytesLit 66 (lIds idOf 1).toList) = true
    simp [compMFOpB, compLitK]
  · show compMFOpB (.bytesLit 66 (lIds idOf 0).toList) = true
    simp [compMFOpB, compLitK]

private theorem exprOps_lHeader {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT)
    (ha : ExprOps (fsPreOpB0 C encT) aE) :
    ExprOps (fsPreOpB0 C encT) (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first
    | exact exprOps_pkLit C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_eqWireSignalHdr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq (P := fsPreOpB0 C encT) C encT rfl _ _ trivial trivial⟩

private theorem exprOps_saltOfSlotAd {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} (ha : ExprOps P a) :
    ExprOps P (saltOfSlotAdExpr ℓ Pt C encT a) :=
  ha

private theorem exprOps_aeadKEnc :
    ExprOps (fsPreOpB0 C encT) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first
    | exact exprOps_pkLit C encT _
    | exact exprOps_idKeyLit C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_aeadKDec :
    ExprOps (fsPreOpB C encT) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (exprOps_idKeyLit C encT _)
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
        (exprOps_eqWireSignalHdr C encT _ _ trivial (exprOps_lHeader C encT _ trivial))
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_aeadREnc :
    ExprOps (fsPreOpB0 C encT) (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKEnc C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_aeadRDec :
    ExprOps (fsPreOpB C encT) (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKDec C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_signalEncodeSerOnly :
    ExprOps (fsPreOpB0 C encT) (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [signalEncodeSerOnlyExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact exprOps_idKeyLit C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem compOps_sampleIdeal {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      CompOps (fsPreOpB0 C encT) (sampU (Γ := Γ) b)) :
    CompOps (fsPreOpB0 C encT) (sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact exprOps_lHeader C encT _ trivial
    | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2
        (exprOps_signalEncodeSerOnly C encT)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem compOps_sampleMsgKey {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      CompOps (fsPreOpB0 C encT) (sampU (Γ := Γ) b)) :
    CompOps (fsPreOpB0 C encT) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) :=
  ⟨hU _, hU _, hU _, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem exprOps_hybOpMacro [DecidableEq Pt] (o) :
    ExprOps (fsPreOpB C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (exprOps_chainGen C encT _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (exprOps_aeadREnc C encT idOf)
  · exact exprOps_aeadRDec C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (exprOps_eqFig8PubAd C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (exprOps_eqWireSaltCt C encT _ _ trivial trivial)
  · trivial

private theorem exprOps_swOpMacro0 [DecidableEq Pt] (o)
    (ho : (match o with | .inl .dec | .inr (.inl .dec) => false | _ => true) = true) :
    ExprOps (fsPreOpB0 C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact exprOps_aeadKEnc C encT idOf
  · exact nomatch ho
  · exact exprOps_saltOfSlotAd C encT _ trivial
  · exact exprOps_eqSlotAd C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact exprOps_eqWireSaltCt C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .bv256Eq = true; rfl, trivial, trivial⟩
  · exact exprOps_aeadREnc C encT idOf
  · exact nomatch ho
  · exact exprOps_saltOfSlotAd C encT _ trivial
  · exact exprOps_eqSlotAd C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact exprOps_eqWireSaltCt C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .bv256Eq = true; rfl, trivial, trivial⟩
  · exact exprOps_lIds C encT idOf _ trivial
  · exact exprOps_lHeader C encT _ trivial
  · exact exprOps_eqWireSignalHdr C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .fitPlain = true; rfl, trivial⟩

private theorem exprOps_swOpMacro [DecidableEq Pt] (o) :
    ExprOps (fsPreOpB C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (a | (b | c))
  · cases a with
    | dec => exact exprOps_aeadKDec C encT idOf
    | _ => exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (exprOps_swOpMacro0 C encT idOf _ rfl)
  · cases b with
    | dec => exact exprOps_aeadRDec C encT idOf
    | _ => exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (exprOps_swOpMacro0 C encT idOf _ rfl)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (exprOps_swOpMacro0 C encT idOf _ rfl)

private theorem redOps_guardTwoStageRed {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop} (cond : Prop) [Decidable cond]
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (hR : Red2Ops P R) (hdAIn : ExprOps P dAIn) (hdR : ExprOps P dR)
    (hdCh : ExprOps P dCh) (hdOut : ExprOps P dOut) :
    Red2Ops P (guardTwoStageRed cond R dAIn dR dCh dOut) := by
  unfold guardTwoStageRed
  split_ifs
  · exact hR
  · exact ⟨⟨(exprOps_renameM dAIn _).2 hdAIn, trivial⟩,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      (exprOps_renameM dCh _).2 hdCh,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      (exprOps_renameM dOut _).2 hdOut⟩

private theorem redOps_lift1Adv_of {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {Ppre Ppost : (atomicFsOps ℓ Pt C encT).Op → Prop}
    (himp : ∀ o, Ppre o → (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ Ppost o)
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) J G Cd rIn aIn .bool .bool)
    (hR : RedOps Ppre R) :
    RedOps Ppost (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R)) :=
  have h1 := redOps_reSampR f R hR
  redOps_inlRed _ _ _ (redOps_liftRed (tblPostOps_fsTblAdv C encT W) _
    ⟨CompOps.mono himp _ h1.1, CompOps.mono himp _ h1.2.1, CompOps.mono himp _ h1.2.2⟩)

private theorem red2Ops_lift2_mono {O' : Ops (atomicSig ℓ Pt)} {ι' κ : Type} {T' : OracleSpec ι'}
    {J : Iface (atomicSig ℓ Pt) T'} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn ch rIn2 out : Ty (atomicSig ℓ Pt)} {P Q : O'.Op → Prop} (hPQ : ∀ o, P o → Q o)
    {R : TwoStageCostedReduction O' J G Cd rIn aIn .bool ch rIn2 out} (h : Red2Ops P R) :
    Red2Ops Q R :=
  ⟨CompOps.mono hPQ _ h.1, CompOps.mono hPQ _ h.2.1, CompOps.mono hPQ _ h.2.2.1,
    CompOps.mono hPQ _ h.2.2.2.1, CompOps.mono hPQ _ h.2.2.2.2.1, CompOps.mono hPQ _ h.2.2.2.2.2⟩

private theorem red2Ops_lift2Adv {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) J G Cd rIn aIn .bool .unit .unit .bool)
    (hR : Red2Ops (fsPreOpB C encT) R) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT W (reSampI J f) (reSampR2 f R)) :=
  red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2 (tblPostOps_fsTblAdv C encT W) _
    (red2Ops_lift2_mono (fsPreOpB_to_liftAdv C encT W) (red2Ops_reSampR2 f R hR)))

private theorem red2Ops_lift2Coin [BitCodec Pt] {w : ℕ} (hw : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (ReductionDsl.coinOnlyBaseIface ℓ Pt)
      G Cd rIn aIn .bool .unit .unit .bool)
    (hR : Red2Ops (fsPreOpB C encT) R) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)) :=
  red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2 (tblPostOps_fsTblCoin C encT) _
    (red2Ops_lift2_mono (fsPreOpB_to_liftCoin C encT) (red2Ops_reSampR2 (fsSampFn ℓ Pt w hw) R hR)))

private theorem prgZeroMacroBundle_sampOps [DecidableEq Pt] (s) :
    CompOps (fsPreOpB C encT) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (compOps_sampleIdeal (ℓ := ℓ) C encT _ fun {_} _ => trivial)
  all_goals trivial

private theorem multiMacroBundle_sampOps [DecidableEq Pt] (s) :
    CompOps (fsPreOpB C encT) ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (compOps_sampleIdeal (ℓ := ℓ) C encT _ fun {_} _ => trivial)
  all_goals trivial

private theorem slotSwMacroBundle_sampOps [DecidableEq Pt] (s) :
    CompOps (fsPreOpB C encT) ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (compOps_sampleIdeal (ℓ := ℓ) C encT _ fun {_} _ => trivial)
  · trivial
  · trivial
  · dsimp only [slotSwMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (compOps_sampleMsgKey (ℓ := ℓ) C encT _ fun {_} _ => trivial)
  · trivial

/-- **1. `pubRed` lifted re-sampled `RedOps`.** -/
theorem pubRedR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) :
    RedOps fsOpB
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).pubRed)) := by
  refine redOps_lift1Adv_of C encT (FsPubG Pt ℓ)
    (J := ReductionDsl.fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) (fsPreOpB_to_liftAdv C encT _) _ ?_
  dsimp only [fsCostedRedsInst]
  split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (fun _ => exprOps_lPubOf C encT _ trivial)
      (fun s => nomatch s) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **2. `prgRedZero` lifted re-sampled `Red2Ops`.** -/
theorem prgRedZeroR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR m : ℕ) :
    Red2Ops fsOpB
      (fsLiftCoin2R ℓ Pt C encT w hw
        (reSampR2 (fsSampFn ℓ Pt w hw)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).prgRedZero m))) :=
  red2Ops_lift2Coin C encT hw _ <| redOps_guardTwoStageRed _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro C encT idOf)
      (prgZeroMacroBundle_sampOps C encT idOf) (fun g => nomatch g))
    trivial trivial trivial trivial

/-- **3. `multiRed` lifted re-sampled `Red2Ops`.** -/
theorem multiRedR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) (la : Bool) :
    Red2Ops fsOpB
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR2 (fsSampFn ℓ Pt w hw)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).multiRed la))) :=
  red2Ops_lift2Adv C encT (SlotG Pt ℓ) (J := ReductionDsl.slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) _ <|
    redOps_guardTwoStageRed _ _ _ _ _ _
      (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro C encT idOf)
        (multiMacroBundle_sampOps C encT idOf) (fun g => by cases g <;> trivial))
      trivial trivial trivial trivial

/-- **4. `slotSaltRed` lifted re-sampled `RedOps`.** -/
theorem slotSaltRedR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR m : ℕ) :
    RedOps fsOpB
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).slotSaltRed m))) := by
  refine redOps_lift1Adv_of C encT (SlotG Pt ℓ) (J := ReductionDsl.slotOtccaTargetIface ℓ Pt)
    (fsSampFn ℓ Pt w hw) (fsPreOpB_to_liftAdv C encT _) _ ?_
  dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro C encT idOf)
      (slotSwMacroBundle_sampOps C encT idOf) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **5. `lSaltRed` lifted re-sampled `RedOps`.** -/
theorem lSaltRedR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) :
    RedOps fsOpB
      (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed)) := by
  refine redOps_lift1Adv_of C encT SaltPrfG
    (J := ReductionDsl.saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) (fsPreOpB_to_liftAdv C encT _) _ ?_
  dsimp only [fsCostedRedsInst]
  split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro C encT idOf)
      (fun s => by
        rcases s with (_ | ⟨⟩) | (_ | _ | _)
        · exact nomatch ‹_›
        · dsimp only [lSaltMacroBundle]
          exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (compOps_sampleIdeal (ℓ := ℓ) C encT _ fun {_} _ => trivial)
        · trivial
        · trivial
        · exact nomatch ‹_›)
      (fun _ => trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **6. `slotWireRed` lifted re-sampled `RedOps`.** -/
theorem slotWireRedR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR m : ℕ) :
    RedOps fsOpB
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).slotWireRed m))) := by
  refine redOps_lift1Adv_of C encT (SlotG Pt ℓ) (J := ReductionDsl.slotOtccaTargetIface ℓ Pt)
    (fsSampFn ℓ Pt w hw) (fsPreOpB_to_liftAdv C encT _) _ ?_
  dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro C encT idOf)
      (slotSwMacroBundle_sampOps C encT idOf) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **7a. `lWireRed` lifted re-sampled `RedOps` on `fsOpB0`** (`.signalMsgParse`-free: 100% covered
today by `CompMFTable.compEMF`!). -/
theorem lWireRedR_ops0 [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) :
    RedOps fsOpB0
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)) := by
  refine redOps_lift1Adv_of C encT (WireG ℓ)
    (J := ReductionDsl.wireOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) (fsPreOpB0_to_liftAdv C encT _) _ ?_
  dsimp only [fsCostedRedsInst]
  split_ifs
  · refine redOps_compilePureRed_on _ _ _ rfl rfl (redOps_of_redOpsB _ _ rfl)
      (exprOps_swOpMacro0 C encT idOf)
      (fun s => by rcases s with e | (_ | _ | e); exact nomatch e; trivial; trivial; exact nomatch e)
      (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **7b. `lWireRed` lifted re-sampled `RedOps` on `fsOpB`.** -/
theorem lWireRedR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) :
    RedOps fsOpB
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)) := by
  have h := lWireRedR_ops0 (ℓ := ℓ) C encT idOf hw qR
  exact ⟨CompOps.mono fsOpB0_imp_fsOpB _ h.1, CompOps.mono fsOpB0_imp_fsOpB _ h.2.1,
    CompOps.mono fsOpB0_imp_fsOpB _ h.2.2⟩

/-- **8. `prgRedAuth` lifted re-sampled `Red2Ops`.** -/
theorem prgRedAuthR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR m : ℕ) :
    Red2Ops fsOpB
      (fsLiftCoin2R ℓ Pt C encT w hw
        (reSampR2 (fsSampFn ℓ Pt w hw)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).prgRedAuth m))) :=
  red2Ops_lift2Coin C encT hw _ <| redOps_guardTwoStageRed _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro C encT idOf)
      (prgZeroMacroBundle_sampOps C encT idOf) (fun g => nomatch g))
    trivial trivial trivial trivial

/-- **9. `multiRedAuth` lifted re-sampled `Red2Ops`.** -/
theorem multiRedAuthR_ops [DecidableEq Pt] [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) (la : Bool) :
    Red2Ops fsOpB
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR2 (fsSampFn ℓ Pt w hw)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).multiRedAuth la))) :=
  red2Ops_lift2Adv C encT (SlotG Pt ℓ) (J := ReductionDsl.slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) _ <|
    redOps_guardTwoStageRed _ _ _ _ _ _
      (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro C encT idOf)
        (multiMacroBundle_sampOps C encT idOf) (fun g => by cases g <;> trivial))
      trivial trivial trivial trivial

end FsOpsProofs

/-! ## 3. Macro-free `SampCode` (`fsAdvSampCode`, `fsCoinSampCode`) -/

section FsSamplers

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)

/-- Macro-free `SampCode` for any padded re-sampled FS assumption interface (`fsPadIface … J_R`). -/
@[expose] def fsAdvSampCode {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : ℕ) (hw : 0 < w)
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampCode (fsPadIface ℓ Pt C encT W J) :=
  atomicSampCodeR w hw hJ

/-- Macro-free `SampCode` for the padded re-sampled FS coin interface (`fsCoinPadIfaceR`). -/
@[expose] def fsCoinSampCode (w : ℕ) (hw : 0 < w) :
    SampCode (fsCoinPadIfaceR ℓ Pt C encT w hw) :=
  atomicSampCodeR w hw rfl

theorem fsAdvSampCode_ok35 {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {qc : BitCodec (Σ g : (fsPadIface ℓ Pt C encT W J).Tag,
      ((fsPadIface ℓ Pt C encT W J).dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : (fsPadIface ℓ Pt C encT W J).Tag,
      ((fsPadIface ℓ Pt C encT W J).dom g).denote),
      (wireSpec (fsPadIface ℓ Pt C encT W J)).Range q)}
    {w : ℕ} (hw : 64 ≤ w) {M : RAMMacros}
    (A : AnsPred (fsPadIface ℓ Pt C encT W J))
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    @SampCodeOK _ (atomicFsOps ℓ Pt C encT) _ _ (fsPadIface ℓ Pt C encT W J) qc ac w M sEnc A 35
      (fsAdvSampCode ℓ Pt C encT W w (by omega) hJ) :=
  atomicSampCodeR_ok35' (qc := qc) (ac := ac) A hw hJ

theorem fsCoinSampCode_ok35 {w : ℕ} {hw0 : 0 < w}
    {qc : BitCodec (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote),
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q)}
    (hw : 64 ≤ w) {M : RAMMacros}
    (A : AnsPred (fsCoinPadIfaceR ℓ Pt C encT w hw0)) :
    @SampCodeOK _ (atomicFsOps ℓ Pt C encT) _ _ (fsCoinPadIfaceR ℓ Pt C encT w hw0) qc ac w M sEnc
      A 35 (fsCoinSampCode ℓ Pt C encT w hw0) :=
  atomicSampCodeR_ok35' (qc := qc) (ac := ac) A hw rfl

theorem fsAdvSampCode_W {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} {N w : ℕ} (hw : 0 < w)
    (hN1 : 1 ≤ N) (hcap : wordCap w ≤ N) (hn : 512 ≤ N)
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampW N (fsAdvSampCode ℓ Pt C encT W w hw hJ) := by
  unfold fsAdvSampCode
  exact atomicSampCodeR_W (I := fsPadIface ℓ Pt C encT W J) hw hN1 hcap hn hJ

theorem fsAdvSampCode_L {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} {C_L w : ℕ} (hw : 35 ≤ w) (hC : 75 ≤ C_L)
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampL C_L (fsAdvSampCode ℓ Pt C encT W w (by omega) hJ) := by
  unfold fsAdvSampCode
  exact atomicSampCodeR_L (I := fsPadIface ℓ Pt C encT W J) hw hC hJ

theorem fsAdvSampCode_R {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} {C_R w : ℕ} (hw : 0 < w) (hC : 3 ≤ C_R)
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampR C_R (fsAdvSampCode ℓ Pt C encT W w hw hJ) := by
  unfold fsAdvSampCode
  exact atomicSampCodeR_R (I := fsPadIface ℓ Pt C encT W J) hw hC hJ

theorem fsCoinSampCode_W {N w : ℕ} (hw : 0 < w)
    (hN1 : 1 ≤ N) (hcap : wordCap w ≤ N) (hn : 512 ≤ N) :
    SampW N (fsCoinSampCode ℓ Pt C encT w hw) :=
  atomicSampCodeR_W (I := fsCoinPadIfaceR ℓ Pt C encT w hw) hw hN1 hcap hn rfl

theorem fsCoinSampCode_L {C_L w : ℕ} {hw0 : 0 < w} (hw : 35 ≤ w) (hC : 75 ≤ C_L) :
    SampL C_L (fsCoinSampCode ℓ Pt C encT w hw0) :=
  atomicSampCodeR_L (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) hw hC rfl

theorem fsCoinSampCode_R {C_R w : ℕ} (hw : 0 < w) (hC : 3 ≤ C_R) :
    SampR C_R (fsCoinSampCode ℓ Pt C encT w hw) :=
  atomicSampCodeR_R (I := fsCoinPadIfaceR ℓ Pt C encT w hw) hw hC rfl

end FsSamplers

/-! ## 4. Site-relativized `PrimOKCOn` / `CompSafeAt` and `lWireRed` 66-byte `lIds` retract -/

section SiteRel

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem CompOKGAt_bind_gsupp {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {p : RAMProgram numRegs}
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat) (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 3 ≤ room) (ρ : Env Γ) (hb : Nat)
    (htk : ∀ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : ∃ Fc, CompOKGAt w M enc A p o lc c offs (dst + 1) (room - 1) tc ρ hb Fc)
    (hk : ∀ x, x ∈ gsupp I A (wireEval c ρ) →
      ∃ Fk, CompOKGAt w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk
        (.cons x ρ) hb Fk)
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    ∃ F, CompOKGAt w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) ρ hb F := by
  classical
  obtain ⟨Fc, hFc, hJc⟩ := hc
  have hk_all : ∀ x : t.denote, ∃ Fk,
      x ∈ gsupp I A (wireEval c ρ) →
        CompOKGAt w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk
          (.cons x ρ) hb Fk := fun x => by
    by_cases hx : x ∈ gsupp I A (wireEval c ρ)
    · obtain ⟨Fk, h⟩ := hk x hx; exact ⟨Fk, fun _ => h⟩
    · exact ⟨fun _ => pure none, fun h => absurd h hx⟩
  choose Fk hFk using hk_all
  let fin := copyFin (dst + 2) dst
  let G : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
    fun x c₁ => obind (Fk x c₁) (fun vc => pure (some (vc.1, execs fin vc.2)))
  refine ⟨bindModel dst Fc Fk, fun c₀ => ?_, ?_⟩
  · show Option.map Prod.fst <$> guardRun I A (obind (Fc c₀) (fun ac => G ac.1 ac.2)) = _
    rw [guardRun_obind, map_obind]
    have hcongr : obind (guardRun I A (Fc c₀))
          (fun ac => Option.map Prod.fst <$> guardRun I A (G ac.1 ac.2)) =
        obind (guardRun I A (Fc c₀)) (fun ac => wireEvalA I A k (.cons ac.1 ρ)) := by
      refine obind_congr _ fun ac hac => ?_
      have hgs : ac.1 ∈ gsupp I A (wireEval c ρ) := by
        change some ac.1 ∈ support (wireEvalA I A c ρ); rw [← hFc c₀, support_map]; exact ⟨some ac, hac, rfl⟩
      simp only [G]; rw [guardRun_obind]
      simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
      exact (hFk ac.1 hgs).1 ac.2
    rw [hcongr, ← obind_map Prod.fst (guardRun I A (Fc c₀)) (fun x => wireEvalA I A k (.cons x ρ)),
      hFc c₀, wireEvalA_bind]
  · have hS := straight_det (spec := wireSpec I) (w := w) (M := M) fin hfin
    rw [copyFin_length] at hS
    have hBC : ∀ x, JSpec (spec := wireSpec I) w M p (o + lc) (lk + 6)
        (fun c₁ => x ∈ gsupp I A (wireEval c ρ) ∧
          FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧
          compFitsW w enc A k (.cons x ρ))
        (fun c₁ v c₃ => ∃ v' c₂, some (v', c₂) ∈ support (Fk x c₁) ∧
          (FrameDiscipline w enc u hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ v' c₂ ∧
            v' ∈ gsupp I A (wireEval k (.cons x ρ))) ∧
          some (v, c₃) ∈ support (pure (some (v', execs fin c₂))) ∧
          v = v' ∧ c₃ = execs fin c₂ ∧ True)
        (tK ρ + 6) (G x) := fun x => by
      by_cases hx : x ∈ gsupp I A (wireEval c ρ)
      · exact JSpec.bind (((hFk x hx).2).mono' (fun _ h => h.2) (fun _ _ _ _ h => h)
            (fun _ h => htk x h.1))
          (fun v => JSpec.ofDet v (execs fin) hS)
          (fun c₁ v c₂ _ h _ hd => (bind_keyC hroom h.2.1 hd.1).1)
      · exact JSpec.vacuous fun _ h => hx h.1
    have hA := hJc.mono (Pre' := fun c₀ => FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧
        compFitsW w enc A (Comp.bind c k) ρ)
      (fun c₀ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
        (fits_bind.1 h.2).1⟩)
      (fun _ _ _ _ h => h) le_rfl
    have hAll := JSpec.bind hA hBC (fun c₀ a c₁ _ h _ hd => by
      have hv := (fits_bind.1 h.2).2 a hd.2
      exact ⟨hd.2, bind_keyK hroom (by have := htk a hd.2; omega) h.1 hd.1 hv.1, hv.2⟩)
    rw [show lc + (lk + 6) = lc + lk + 6 by omega] at hAll
    dsimp only
    refine hAll.mono (fun _ h => h) ?_ (by omega)
    rintro c₀ v c₃ ⟨hP0, hfit⟩ ⟨a, c₁, -, ⟨hdc, hga⟩, -, v', c₂, -, ⟨hdk, hgv⟩, -, rfl, rfl, -⟩
    have hv := (fits_bind.1 hfit).2 a hga; have htka := htk a hga
    have hK := bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP0 hdc hv.1
    have hfp := (bind_keyC hroom hK hdk).2
    have hm1 := (Mid.ofDisc hdc).widen (dst := dst) (room := room) (by omega) (by omega)
    have hm2 := (Mid.ofDisc hdk).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨FinPost.discipline (hm1.trans hm2) (by omega) hfp (by rw [copyFin_length]; omega),
      gsupp_bind A hga hgv⟩

/-- `CompOKG_bind` restricted to `hk` holding on values `x ∈ gsupp I A (wireEval c ρ)`. -/
theorem CompOKG_bind_gsupp {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {Γ : List (Ty S)} {t u : Ty S}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat) (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CompOKG w M enc A p o lc c offs (dst + 1) (room - 1) tc)
    (hk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → ∀ hb,
      ∃ Fk, CompOKGAt w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk
        (.cons x ρ) hb Fk)
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    CompOKG w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) :=
  fun ρ hb => CompOKGAt_bind_gsupp c k offs dst room o lc lk tc tk tK hroom ρ hb
    (htk ρ) (hc ρ hb) (fun x hx => hk ρ x hx hb) hfin

/-- **`PrimOKC` restricted to head values satisfying `Qx : d.denote → Prop`.** -/
@[expose] def PrimOKCOn (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (g : Gen) (len req : Nat) {d u : Ty S} (Qx : d.denote → Prop)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) →
      ∀ (x : d.denote) (ρ : Env Δ), Qx x → ∀ hb,
        ∃ F, CompOKGAt w M enc A p o len (cmP Δ) offs dst room time (.cons x ρ) hb F

theorem PrimOKC.toOn {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {g : Gen} {len req : Nat} {d u : Ty S} (Qx : d.denote → Prop)
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (h : PrimOKC w M enc A g len req cmP Y) : PrimOKCOn w M enc A g len req Qx cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨time, ht, hok⟩ := h.2 Δ
    ⟨time, ht, fun p offs dst room o hr hb x ρ _ hb' => hok p offs dst room o hr hb (.cons x ρ) hb'⟩⟩

theorem PrimOKCOn.mono_time {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {g : Gen} {len req : Nat} {d u : Ty S} {Qx : d.denote → Prop}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
    (h : PrimOKCOn w M enc A g len req Qx cmP Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCOn w M enc A g len req Qx cmP Y' :=
  ⟨h.1, fun Δ =>
    let ⟨time, ht, hok⟩ := h.2 Δ
    ⟨time, fun x ρ => (ht x ρ).trans (hY x), hok⟩⟩

open Classical in
/-- **Native `query` primitive restricted to `Qx` (loose word-image form).** -/
theorem queryPrimOKN_loose_on {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag) (Qx : (I.dom g).denote → Prop)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, Qx x → OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKCOn (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 Qx
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) := by
  refine ⟨codeQueryN_length hlS hlG hlD, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (L (envHead ρ)) + 12, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o _ hblk x ρ' hQx hb
  simp only [CompOKGAt, envHead_cons]
  have hoQ : o + 4 + lS = o + (4 + lS) := by omega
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
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧
      aEnc I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
        (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length))
        (fun c c' => c' = gK c ∧
          TailPost w enc (I.cod g) a (aEnc I g x a) hb dst (tD (bsf a).length) c c')
        (tG (aEnc I g x a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := by
    intro a
    by_cases ha : A g x a
    · obtain ⟨hIn, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn
        rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A g x a → (aEnc I g x a).length ≤ L x := fun a ha => hL x a ha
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
        obtain ⟨-, _, _, _, _, hfit, -⟩ := hc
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
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
  have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
    intro c hc
    obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    exact fits_mono (by omega) hF
  have hin : ∀ c, PreQ c → ∃ rest,
      queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc
    obtain ⟨⟨_, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec⟩ := hOut _ _ x hQx hO
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
      rw [hQ, ← packBits_length hw, hwsl]
    refine ⟨rest, ?_⟩
    unfold queryIn
    rw [hm, unpackWords_writeWords_take _ _ _ hwf]
    exact hdec
  have hok : ∀ c a, PreQ c → A g x a → queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha
    obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEnc I g x a)
    exact ⟨fits_mono (show (aEnc I g x a).length ≤ _ by omega) hF,
      fits_mono (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF⟩
  have hK : ∀ a, A g x a → JSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
      (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length))
      (fun qc v c' => v = a ∧ c' = gK a qc ∧
        TailPost w enc (I.cod g) a (aEnc I g x a) hb dst (tD (bsf a).length) qc c')
      (tG (L x) + 4 + tD (L x) + 3) (fun c => pure (some (a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet a (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha); have := hmD (hbsL a ha); omega
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A g x a →
      TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length)
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) := by
    intro c a _ hc ha
    obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEnc I g x a)
    have h3 := hmD (hbsL a ha)
    refine ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]
      exact fits_mono (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; exact hfd
    · rw [hne c a regC (by decide)]
      exact fits_mono (show c.data.regs regC + (aEnc I g x a).length + tD (bsf a).length ≤ _
        by omega) hF
  have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T,
      runIn (spec := wireSpec I) w M p (o + (4 + lS) + 1) (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) T
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro c a hpc hc ha hok' T
    obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨_, hGB⟩ := hG p _ hBG g x a (spec := wireSpec I)
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha]))
      (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact hok'.2
    · rw [hne c a regQ (by decide)]; exact hQ
  have ht : ∀ c a, PreQ c → A g x a → 1 + wordsFor w (c.data.regs regQ) +
      (packBits w (aEnc I g x a)).length + (tG (L x) + 4 + tD (L x) + 3) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD (L x) + 3) := by
    intro c a hc ha
    obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEnc I g x a)
    have := hLa a ha
    omega
  have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen (spec := wireSpec I) (o := o + (4 + lS)) (lK := lG + 4 + lD + 3)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A g x a) hok hK
    hpre hbad
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]; omega)
    ht
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
    obtain ⟨_, -, h0, _, hbhp, hfit', -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOut _ _ x hQx hO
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
  · rintro c v c₂ ⟨_, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hva, hc₂, hTP⟩
    subst v; subst hc₂
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOut _ _ x hQx hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    subst hc₁
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
      rw [hhp, hHp1]
    have hcC : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regC =
        c.data.regs regHp + (packBits w (qEnc I g x)).length := by
      rw [hcur, hC1, hwslen]
    have hqfp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regFp (by decide)
    have hqhp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regHp (by decide)
    have hqC := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regC (by decide)
    have h1 := hLa a ha
    have h2 := hbsL a ha
    have h3 := hmD h2
    have h4 : (packBits w (qEnc I g x)).length ≤ tS x := by rw [← hwslen]; exact hwsl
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

/-- **Assembled native `PrimOKCOn`** for `codeQueryN`: identical to `QueryGN.queryPrimOKN`, except
`hdec` is required only on arguments `x` satisfying `Qx x`! -/
theorem queryPrimOKN_on {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag) (Qx : (I.dom g).denote → Prop)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, Qx x → OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKCOn (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 Qx
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) := by
  refine queryPrimOKN_loose_on hw g Qx hlS hlG hlD hKS2 hKD hS ?_ hG hD hsplitN hL hmG hmD
  intro n ws x hQx hO
  obtain ⟨hws, hn⟩ := hOut n ws x hQx hO
  refine ⟨congrArg List.length hws, hn, [], ?_⟩
  rw [hws, hn]
  obtain ⟨k, -, he⟩ := packBits_spec hw
    (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
  rw [he]
  simpa using hdec x hQx

/-- Query-code correctness restricted to `(g, x)` pairs satisfying `U g x`. -/
@[expose] def QueryCodeOKAt (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : (g : I.Tag) → (I.dom g).denote → Prop) (qc : QueryCode I) :
    Prop :=
  ∀ g, PrimOKCOn (O := O) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g) (U g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

private theorem compOKGAt_queryOn {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Qx : (I.dom g).denote → Prop} {ge gQ : Gen} {le re lQ rQ : Nat}
    {tE : Env Γ → Nat} {tP : Env (I.dom g :: Γ) → Nat}
    (hlE : ∀ offs dst o, (ge offs dst o).length = le)
    (hlP : ∀ offs dst o, (gQ offs dst o).length = lQ)
    (okE : ∀ p offs dst room o, re ≤ room → BlockAt p o (ge offs dst o) →
      ExprOK w M enc p o le e offs dst room tE)
    (okP : ∀ p offs dst room o, rQ ≤ room → BlockAt p o (gQ offs dst o) →
      ∀ (x : (I.dom g).denote) (ρ : Env Γ), Qx x → ∀ hb,
        ∃ F, CompOKGAt w M enc A p o lQ (Comp.query (O := O) g (.var .zero)) offs dst room tP (.cons x ρ) hb F)
    (offs : Slots) (dst room o : Nat) (hr : max 3 (max (re + 1) (rQ + 2)) ≤ room)
    (hblk : BlockAt p o (codePrim ge le gQ offs dst o))
    (ρ : Env Γ) (hQx : Qx (e.eval ρ)) (hb : Nat) :
    ∃ F, CompOKGAt w M enc A p o (le + lQ + 6) (Comp.query g e) offs dst room
      (fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6) ρ hb F := by
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + le) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + le + lQ) hblk.right (by simp only [List.length_append, hlE, hlP]; omega)
  obtain ⟨F, hF1, hF2⟩ := CompOKGAt_bind_gsupp (Comp.ret e) (Comp.query g (.var .zero)) offs dst room
    o le lQ tE tP (fun ρ => tP (.cons (e.eval ρ) ρ)) (by omega) ρ hb
    (fun x hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKG_ret e (okE p offs (dst + 1) (room - 1) o (by omega) hE') ρ hb)
    (fun x hx => by
      obtain rfl := eq_of_mem_gsupp_ret hx
      exact okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + le) (by omega) hP' _ ρ hQx hb) hfin
  have hw : wireEval (Comp.bind (.ret e) (Comp.query g (.var .zero))) ρ = wireEval (Comp.query g e) ρ := by
    simp only [wireEval, Expr.eval]; rfl
  refine ⟨F, fun c => by rw [hF1 c]; dsimp only [wireEvalA]; rw [hw],
    hF2.mono (fun c ⟨hfp, hfit⟩ => ⟨hfp, hfit.1, fun x hxs => by
      obtain rfl := eq_of_mem_gsupp_ret hxs
      exact ⟨exprFitsW_val w enc e ρ hfp.2.2.2.2.2.2 hfit.1, trivial, hfit.2⟩⟩)
      (fun _ _ _ _ ⟨hd, hg⟩ => ⟨hd, by rwa [hw] at hg⟩) le_rfl⟩

/-- `genC_query` under `PrimOKCOn (U g)` when `∀ ρ, U g (e.eval ρ)`. -/
theorem genC_queryOn {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Qx : (I.dom g).denote → Prop} (he_Q : ∀ ρ : Env Γ, Qx (e.eval ρ))
    {ge : Gen} {le re : Nat} {Xe : Env Γ → Nat} {gQ : Gen} {lQ rQ : Nat}
    {XQ : (I.dom g).denote → Nat}
    (hP : PrimOKCOn (O := O) w M enc A gQ lQ rQ Qx (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6,
    fun ρ => by
      have h1 := hbE ρ; have h2 := hbP (e.eval ρ) ρ; dsimp only at h2
      simp only [Comp.cost, Nat.mul_add]; omega,
    fun p offs dst room o hr hblk ρ hb =>
      compOKGAt_queryOn g e hlE hlP okE okP offs dst room o hr hblk ρ (he_Q ρ) hb⟩

/-- **`bind c (.query g (.var .zero))` under `PrimOKCOn (U g)`** when every `x` in the guarded
support of `c` satisfies `U g x`! -/
theorem genC_bind_queryOn {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (E : ExtCode O) {Γ : List (Ty S)} (g : I.Tag)
    (c : Comp O I Γ (I.dom g)) {Qx : (I.dom g).denote → Prop}
    (hc_Q : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → Qx x)
    {gc gQ : Gen} {lc rc lQ rQ : Nat} {Xc X : Env Γ → Nat}
    {Xk : Env (I.dom g :: Γ) → Nat} {XQ : (I.dom g).denote → Nat}
    (hC : GenOKC w M enc A B gc lc rc Xc c)
    (hP : PrimOKCOn (O := O) w M enc A gQ lQ rQ Qx (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hB6 : 6 ≤ B)
    (hXk : ∀ ρ : Env (I.dom g :: Γ), XQ (ρ.get .zero) + 6 ≤ Xk ρ)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) :
    GenOKC w M enc A B
      (codeLet gc
        (codePrim (compileExpr w E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
          (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g))) gQ)
        lc (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6))
      (lc + (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6) + 6)
      (max 3 (max (rc + 1)
        (max 3 (max (exprReq E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + 1) (rQ + 2)) + 2)))
      X (Comp.bind c (Comp.query g (.var .zero))) := by
  have hE0 : GenOK w M enc B (compileExpr w E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
      (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
      (exprReq E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
      (fun _ => 0) (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) :=
    gen_leaf (O := O) (.var .zero) (fun offs dst => copyFin (varSlot offs .zero) dst) 6 6
      (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
      (fun _ offs dst room o hr hb => ExprOK_var (O := O) .zero offs dst room o hr hb)
  obtain ⟨hlE, tE, hbE, okE⟩ := hE0
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ (I.dom g :: Γ)
  let lk := exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6
  let tk : Env (I.dom g :: Γ) → Nat := fun ρ' => tE ρ' + tP (.cons (ρ'.get .zero) ρ') + 6
  let tK : Env Γ → Nat := fun ρ => B * (Comp.query g (.var .zero : Expr O (I.dom g :: Γ) _)).cost +
    (X ρ - Xc ρ)
  have htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ := fun ρ x hx => by
    have h1 := hbE (.cons x ρ); have h2 := hbP x (.cons x ρ)
    have h3 := hXk (.cons x ρ); have h4 := (hX ρ).2 x hx
    dsimp only [tk, tK] at h1 h2 h3 ⊢
    have hgx : (Env.cons x ρ).get .zero = x := rfl
    rw [hgx] at h3 ⊢
    simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one] at h1 ⊢; omega
  refine ⟨fun offs dst o => by simp [codeLet, codePrim, hlC, hlE, hlP, copyFin_length]; omega,
    fun ρ => tC ρ + tK ρ + 6,
    fun ρ => by have := hbC ρ; have := (hX ρ).1; dsimp only [tK]; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeLet] at hblk
  have hC' := hblk.left.left
  have hK' := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have hfin := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, codePrim, hlE, hlP, copyFin_length, lk]; omega)
  exact CompOKG_bind_gsupp c (Comp.query g (.var .zero)) offs dst room o lc lk tC tk tK
    (by omega) htk (okC p offs (dst + 1) (room - 1) o (by omega) hC')
    (fun ρ x hx hb => compOKGAt_queryOn g (.var .zero) hlE hlP okE okP
      ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) hK' (.cons x ρ) (hc_Q ρ x hx) hb)
    hfin

/-- Witness that `k = .query g (.var .zero)` whose query argument comes from `c`. -/
inductive BindQueryVar0 (A : AnsPred I) (U : (g : I.Tag) → (I.dom g).denote → Prop)
    {Γ : List (Ty S)} : {t u : Ty S} → Comp O I Γ t → Comp O I (t :: Γ) u → Prop
  | mk (g : I.Tag) (c : Comp O I Γ (I.dom g))
      (h : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → U g x) :
      BindQueryVar0 A U c (.query g (.var .zero))

/-- Structural query-safety predicate on `Comp O I Γ t`, extending `QueriesIn` with
`BindQueryVar0` (supporting lifted `.query` sites whose argument comes from a preceding
`liftE` computation!). -/
@[expose] def CompSafeAt (A : AnsPred I) (U : (g : I.Tag) → (I.dom g).denote → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ => True
  | _, _, .query g e => ∀ ρ, U g (e.eval ρ)
  | _, _, .bind c k => CompSafeAt A U c ∧ (CompSafeAt A U k ∨ BindQueryVar0 A U c k)
  | _, _, .ite _ c d => CompSafeAt A U c ∧ CompSafeAt A U d
  | _, _, .caseOpt _ n s => CompSafeAt A U n ∧ CompSafeAt A U s
  | _, _, .caseSum _ l r => CompSafeAt A U l ∧ CompSafeAt A U r
  | _, _, .iter _ _ body => CompSafeAt A U body
  | _, _, .findM _ _ p => CompSafeAt A U p
  | _, _, .anyM _ _ p => CompSafeAt A U p
  | _, _, .mapM _ _ f => CompSafeAt A U f
  | _, _, .consumeFirstM _ _ p _ => CompSafeAt A U p
  | _, _, .foldM _ _ _ f => CompSafeAt A U f

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem compSafeAt_of_queriesIn {A : AnsPred I} {U₀ : I.Tag → Prop}
    {U : (g : I.Tag) → (I.dom g).denote → Prop} (hU : ∀ g x, U₀ g → U g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U₀ c → CompSafeAt A U c
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _, _ => trivial
  | _, _, .query g e, h => fun ρ => hU g (e.eval ρ) h
  | _, _, .bind c k, h =>
    ⟨compSafeAt_of_queriesIn hU c h.1, Or.inl (compSafeAt_of_queriesIn hU k h.2)⟩
  | _, _, .ite _ c d, h =>
    ⟨compSafeAt_of_queriesIn hU c h.1, compSafeAt_of_queriesIn hU d h.2⟩
  | _, _, .caseOpt _ n s, h =>
    ⟨compSafeAt_of_queriesIn hU n h.1, compSafeAt_of_queriesIn hU s h.2⟩
  | _, _, .caseSum _ l r, h =>
    ⟨compSafeAt_of_queriesIn hU l h.1, compSafeAt_of_queriesIn hU r h.2⟩
  | _, _, .iter _ _ body, h => compSafeAt_of_queriesIn hU body h
  | _, _, .findM _ _ p, h => compSafeAt_of_queriesIn hU p h
  | _, _, .anyM _ _ p, h => compSafeAt_of_queriesIn hU p h
  | _, _, .mapM _ _ f, h => compSafeAt_of_queriesIn hU f h
  | _, _, .consumeFirstM _ _ p _, h => compSafeAt_of_queriesIn hU p h
  | _, _, .foldM _ _ _ f, h => compSafeAt_of_queriesIn hU f h

private def compXBQueryInv (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → (Env Γ → Nat) → Prop
  | _, _, .query g e, X => ∀ ρ, exprExtra E e ρ + EC.queryX g (e.eval ρ) ≤ X ρ
  | _, _, _, _ => True

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
private theorem compXB_query_inv {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (h : CompXB A E EC cm X) : compXBQueryInv E EC cm X := by
  cases h with
  | query _ _ _ hq => exact hq
  | _ => trivial

/-- **`compileComp` correctness under `CompSafeAt A U` and `QueryCodeOKAt … U`** (for any `ExtCode`
satisfying expression-compiler correctness on `P`). -/
theorem asmCompileComp_okOn_at {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKAt (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} (hSafe : CompSafeAt A U cm)
    {X : Env Γ → Nat} (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps P cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hSafe hO
  induction hX with
  | ret e X h =>
    intro _ hO'
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X hcX hkX h ihc ihk =>
    intro hS hO'
    rcases hS with ⟨hSc, hSk | hBQ⟩
    · exact genC_bind c k (ihc hSc hO'.1) (ihk hSk hO'.2) h (by omega)
    · cases hBQ with
      | mk g c hc_Q =>
        have hqk := compXB_query_inv hkX
        have hqk' : ∀ ρ : Env (I.dom g :: _), qc.XQ g (ρ.get .zero) + 6 ≤ Xk ρ := by
          intro ρ
          have := hqk ρ
          simpa [compXBQueryInv, Expr.eval, exprExtra, asmExtCodeC, mkExtCodeC] using this
        exact genC_bind_queryOn E g c hc_Q (ihc hSc hO'.1) (hqc g) (by omega) hqk' h
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hS hO'
    exact (genC_ite b c d (hExpr b hO'.1) (ihc hS.1 hO'.2.1) (ihd hS.2 hO'.2.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hS hO'
    exact (genC_caseOpt e n s (hExpr e hO'.1) (ihn hS.1 hO'.2.1) (ihs hS.2 hO'.2.2)
      (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hS hO'
    exact (genC_caseSum e l r (hExpr e hO'.1) (ihl hS.1 hO'.2.1) (ihr hS.2 hO'.2.2)
      (by omega)).mono_X h
  | sample s e _ h =>
    intro _ hO'
    exact (genC_sample s e hsc (hExpr e hO')).mono_X h
  | query g e _ h =>
    intro hS hO'
    exact (genC_queryOn g e hS (hqc g) (hExpr e hO')).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hS hO'
    exact (genC_iter n e body Y (hExpr e hO'.1) (ihb hS hO'.2) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hS hO'
    exact (genC_findM K l p (hExpr l hO'.1) (ihp hS hO'.2) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hS hO'
    exact (genC_anyM K l p (hExpr l hO'.1) (ihp hS hO'.2) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hS hO'
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hS hO'.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hS hO'
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1)
      (ihp hS hO'.2.1) (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hS hO'
    exact (genC_foldM K l z f Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hS hO'.2.2) hY
      (by omega)).mono_X h

end SiteRel

section SumInlGen

variable {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem sumInl_comp_of_asmOn_ops {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop)
    (hE₁ : ExtOKOn P₁ w M enc B E₁) (hsc : SampCodeOK (O := O₁.sum O₂) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O₁.sum O₂) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O₁.sum O₂) w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp (Ops.sum O₁ O₂) I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm X)
    (hOc : CompOps (Sum.elim P₁ (fun _ => False)) cm) (hUc : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm)
      (compLen (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm)
      (compReq (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ' t')
      (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) =>
    compileExpr_sumInl_okOn (O₂ := O₂) (M := M) (enc := enc) E₁ hE₁ hB hw e he
  revert hOc hUc
  induction hX with
  | ret e X h =>
    intro hO' _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
    refine ⟨hl, time, fun ρ => by have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
      fun p offs dst room o hr hblk => CompOKG_ret e (ok p offs dst room o hr hblk)⟩
  | bind c k _ _ _ _ _ h ihc ihk => intro hO' hU'; exact genC_bind c k (ihc hO'.1 hU'.1) (ihk hO'.2 hU'.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd => intro hO' hU'; exact (genC_ite b c d (hExpr b hO'.1) (ihc hO'.2.1 hU'.1) (ihd hO'.2.2 hU'.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs => intro hO' hU'; exact (genC_caseOpt e n s (hExpr e hO'.1) (ihn hO'.2.1 hU'.1) (ihs hO'.2.2 hU'.2) (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr => intro hO' hU'; exact (genC_caseSum e l r (hExpr e hO'.1) (ihl hO'.2.1 hU'.1) (ihr hO'.2.2 hU'.2) (by omega)).mono_X h
  | sample s e _ h => intro hO' _; exact (genC_sample s e hsc (hExpr e hO')).mono_X h
  | query g e _ h => intro hO' hU'; exact (genC_queryAt g e (hqc g hU') (hExpr e hO')).mono_X h
  | iter n e body _ Y _ _ hY h ihb => intro hO' hU'; exact (genC_iter n e body Y (hExpr e hO'.1) (ihb hO'.2 hU') hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp => intro hO' hU'; exact (genC_findM K l p (hExpr l hO'.1) (ihp hO'.2 hU') (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp => intro hO' hU'; exact (genC_anyM K l p (hExpr l hO'.1) (ihp hO'.2 hU') (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf => intro hO' hU'; exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hO'.2 hU')).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp => intro hO' hU'; exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hO'.2.1 hU') (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf => intro hO' hU'; exact (genC_foldM K l z f Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hO'.2.2 hU') hY (by omega)).mono_X h

/-- **1-stage `RedGenOK1` on `ExtCode.sumInl O₂ E₁`** from `ExtOKOn P₁` on `E₁` and
`QueryCodeOKOn U`. -/
theorem sumInl_gen_of_asmOn_ops {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (hE₁ : ExtOKOn P₁ w M enc B E₁) (hsc : SampCodeOK (O := O₁.sum O₂) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O₁.sum O₂) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O₁.sum O₂) w M enc A B mc)
    (hO : RedOps (Sum.elim P₁ (fun _ => False)) R) (hU : RedQueriesIn U R)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) R :=
  ⟨fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.1 hU.init,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.1 hU.handle,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2 hU.finish⟩

/-- **2-stage `RedGenOK` on `ExtCode.sumInl O₂ E₁`** from `ExtOKOn P₁` on `E₁` and
`QueryCodeOKOn U`. -/
theorem sumInl_gen2_of_asmOn_ops {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (hE₁ : ExtOKOn P₁ w M enc B E₁) (hsc : SampCodeOK (O := O₁.sum O₂) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O₁.sum O₂) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O₁.sum O₂) w M enc A B mc)
    (hO : Red2Ops (Sum.elim P₁ (fun _ => False)) R) (hU : RedQueriesIn2 U R)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) R :=
  ⟨fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.1 hU.init,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.1 hU.handlePre,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.1 hU.chDone,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.2.1 hU.resume,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.2.2.1 hU.handlePost,
   fun hX => sumInl_comp_of_asmOn_ops E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.2.2.2 hU.finish⟩

end SumInlGen

/-! ### `lWireRed` 66-byte `lIds` retract (`lWireAd66`) and closed `RedGenOK1 35` -/

section LWireRetract

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}

/-- Site-level domain predicate on `fsPadIface ℓ Pt (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)`:
unconditional (`True`) on all primitive/rest tags, and `ad.length = 66` on the two `WireG` tags
`.inl (.inr (.inr .enc))` and `.inl (.inr (.inr .dec))`. -/
@[expose] def lWireAd66 {w : ℕ} {hw : 0 < w} :
    (g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).Tag) →
      ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).dom g).denote → Prop
  | .inl (.inr (.inr .enc)), (ad, _) => ad.length = 66
  | .inl (.inr (.inr .dec)), (ad, _) => ad.length = 66
  | .inl (.inl _), _ => True
  | .inl (.inr (.inl s)), _ => nomatch s.2
  | .inr _, _ => True

/-- **Exact decode-after-encode round trip on `lWireAd66`**: under `LawfulBitCodec` on the trusted
summed wire domain `(sessPrimSpec ℓ Pt + WireG ℓ).Domain`, the `WireSurj` pull-back `domCodec`
inverts `encode` on **every** `(g, x)` satisfying `lWireAd66 g x`! -/
theorem lWireAd66_decode_encode {w : ℕ} {hw : 0 < w}
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + WireG ℓ).Domain)
    (g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).Tag)
    (x : ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).dom g).denote)
    (hgx : lWireAd66 (C := C) (encT := encT) g x) :
    let B := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (wireOtccaSurjR ℓ Pt w hw)
    @BitCodec.decode _ B.domCodec (@BitCodec.encode _ B.domCodec ⟨g, x⟩) = some (⟨g, x⟩, []) := by
  intro B
  show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + WireG ℓ).Domain)
      (BitCodec.encode (B.toQ g x))).map (fun p => (B.ofQ p.1, p.2)) = some (⟨g, x⟩, [])
  have hdec := hL (B.toQ g x) []
  simp only [List.append_nil] at hdec
  rw [hdec]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  let hP := padPrimBij ℓ Pt (WireG ℓ) (fsCovAdv ℓ Pt C encT (WireG ℓ))
    (wireOtccaTargetIfaceR ℓ Pt w hw)
  let hI := wireOtccaSurjR ℓ Pt w hw
  rcases g with (o | ⟨_, hs⟩ | g₀) | r
  · exact sLiftOfQ_toQ_ptag hP hI (.inl o) x
  · exact nomatch hs
  · refine sLiftOfQ_toQ_inr hP hI g₀ x ?_
    cases g₀ with
    | enc => exact wireOtccaSurj_ofQ_toQ ℓ Pt .enc x hgx
    | dec => exact wireOtccaSurj_ofQ_toQ ℓ Pt .dec x hgx
  · exact sLiftOfQ_toQ_ptag hP hI (.inr (.inr r)) x

omit [BitCodec Pt] in
private theorem liftE_eq_ret_of_qFree {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂) :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t),
      qFree tbl e = true → liftE I' Emb tbl stbl e = .ret e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, hq => by
    have h1 : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, h1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _, _, .mulK _ _, hq | _, _, .divK _ _, hq | _, _, .modK _ _, hq | _, _, .not _, hq
  | _, _, .fst _, hq | _, _, .snd _, hq | _, _, .inl _, hq | _, _, .inr _, hq
  | _, _, .some _, hq | _, _, .len _, hq | _, _, .tconst _, hq
  | _, _, .add _ _, hq | _, _, .sub _ _, hq | _, _, .lt _ _, hq | _, _, .eqN _ _, hq
  | _, _, .and _ _, hq | _, _, .pair _ _, hq | _, _, .cons _ _, hq | _, _, .take _ _, hq
  | _, _, .appendL _ _ _, hq | _, _, .findB _ _ _, hq | _, _, .anyB _ _ _, hq
  | _, _, .mapB _ _ _, hq | _, _, .tget _ _, hq | _, _, .letE _ _, hq
  | _, _, .ite _ _ _, hq | _, _, .caseOpt _ _ _, hq | _, _, .caseSum _ _ _, hq
  | _, _, .foldrB _ _ _ _, hq | _, _, .tset _ _ _, hq => by
    simp only [liftE, guardQ, hq, ↓reduceIte]

omit [BitCodec Pt] in
private theorem mem_gsupp_bind_elim {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S' T'} {A : AnsPred I'} {Γ : List (Ty S')} {t u : Ty S'}
    {c : Comp O' I' Γ t} {k : Comp O' I' (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (hv : v ∈ gsupp I' A (wireEval (Comp.bind c k) ρ)) :
    ∃ x ∈ gsupp I' A (wireEval c ρ), v ∈ gsupp I' A (wireEval k (.cons x ρ)) := by
  change some v ∈ support (wireEvalA I' A (Comp.bind c k) ρ) at hv
  rw [wireEvalA_bind] at hv
  obtain ⟨x, hx, hvk⟩ := mem_support_obind hv
  exact ⟨x, hx, hvk⟩

omit [BitCodec Pt] in
private theorem gsupp_inlR_liftE_pair_fst {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂) (Rt : RestQ S' T₂)
    (A : AnsPred (Iface.addRest (withOpQ I' Emb tbl stbl) Rt))
    {Γ : List (Ty S')} {t₁ t₂ : Ty S'} (e₁ : Expr O' Γ t₁) (e₂ : Expr O' Γ t₂)
    (hq₁ : qFree tbl e₁ = true) (ρ : Env Γ) (x : (Ty.prod t₁ t₂).denote)
    (hx : x ∈ gsupp (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A
      (wireEval (Comp.inlR _ Rt (liftE I' Emb tbl stbl (.pair e₁ e₂))) ρ)) :
    x.1 = e₁.eval ρ := by
  have hp : liftE I' Emb tbl stbl (.pair e₁ e₂) =
      guardQ tbl (.pair e₁ e₂)
        (.bind (liftE I' Emb tbl stbl e₁)
          (.bind ((liftE I' Emb tbl stbl e₂).renameM (fun _ v => .succ v))
            (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := rfl
  rw [hp] at hx
  unfold guardQ at hx
  split_ifs at hx with hqp
  · dsimp only [Comp.inlR] at hx
    have h := eq_of_mem_gsupp_ret hx
    simpa [Expr.eval] using congrArg Prod.fst h
  · rw [liftE_eq_ret_of_qFree I' Emb tbl stbl e₁ hq₁] at hx
    dsimp only [Comp.inlR] at hx
    obtain ⟨v₁, hv₁, hx'⟩ := mem_gsupp_bind_elim hx
    obtain rfl := eq_of_mem_gsupp_ret hv₁
    obtain ⟨v₂, _, hx''⟩ := mem_gsupp_bind_elim hx'
    obtain rfl := eq_of_mem_gsupp_ret hx''
    rfl

omit [BitCodec Pt] in
private theorem qFree_fsTblAdv_of_isInl {ιW : Type} (W : OracleSpec ιW)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (h : ExprOps IsInlOp e) :
    qFree (fsTblAdv ℓ Pt C encT W) e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    rcases o with o₁ | o₂
    · simp only [qFree, Bool.and_eq_true, Bool.not_eq_true', ih h.2, and_true]
      rfl
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp | tget _ _ iha ihb
  | letE _ _ iha ihb =>
    first
      | (simp only [qFree, iha h.1, ihb h.2, Bool.and_self])
      | (simp only [qFree, ihl h.1, ihp h.2, Bool.and_self])
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [qFree, ihc h.1, iha h.2.1, ihb h.2.2, Bool.and_self]

omit [BitCodec Pt] in
private theorem queriesIn_inlR_aux {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S' T') (Rt : RestQ S' T') {U : (Iface.addRest I' Rt).Tag → Prop}
    {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t)
    (hc : QueriesIn (fun g => U (.inl g)) c) :
    QueriesIn U (Comp.inlR I' Rt c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

omit [BitCodec Pt] in
private theorem exprOps_tbl_true {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O' T') {P : {o : O'.Op // (tbl o).isSome = true} → Prop} (hP : ∀ x, P x)
    {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t) :
    ExprOps (fun o => ∀ (h : (tbl o).isSome = true), P ⟨o, h⟩) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨fun h => hP ⟨o, h⟩, ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => exact ⟨iha, ihb⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩

omit [BitCodec Pt] in
private theorem compOps_tbl_true {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I' : Iface S' T₁}
    (tbl : OpQTbl O' T₂) {P : {o : O'.Op // (tbl o).isSome = true} → Prop} (hP : ∀ x, P x)
    {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t) :
    CompOps (fun o => ∀ (h : (tbl o).isSome = true), P ⟨o, h⟩) c := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_tbl_true tbl hP e
  | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    exact ⟨exprOps_tbl_true tbl hP b, ih1, ih2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact ⟨exprOps_tbl_true tbl hP e, ih⟩
  | consumeFirstM _ l _ mk ih =>
    exact ⟨exprOps_tbl_true tbl hP l, ih, exprOps_tbl_true tbl hP mk⟩
  | foldM _ l z _ ih =>
    exact ⟨exprOps_tbl_true tbl hP l, exprOps_tbl_true tbl hP z, ih⟩

omit [BitCodec Pt] in
private theorem queriesIn_inlR_liftE {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    QueriesIn
      (fun g : (fsPadIface ℓ Pt C encT W J).Tag =>
        match g with | .inl (.inr (.inr _)) => False | _ => True)
      (Comp.inlR _ (padRestL ℓ Pt W fsCov)
        (liftE J (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl J) e)) :=
  queriesIn_inlR_aux _ (padRestL ℓ Pt W fsCov) _
    (queriesIn_liftE e (exprOps_tbl_true (fsTblAdv ℓ Pt C encT W) (fun _ => trivial) e))

private theorem compSafeAt_inlR_liftE_lWire {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftE (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw)) e)) := by
  refine compSafeAt_of_queriesIn (fun g _ hg => ?_) _ (queriesIn_inlR_liftE (WireG ℓ) e)
  rcases g with (o | ⟨_, hs⟩ | _) | r
  · trivial
  · exact nomatch hs
  · exact hg.elim
  · trivial

private theorem compSafeAt_renameM_of_queriesIn_nonWire {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (ReductionDsl.wireOtccaTargetIface ℓ Pt) Γ t)
    (hc : QueriesIn (fun _ => False) c) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) c))) := by
  have hrc : QueriesIn (fun _ => False) (reSampC (fsSampFn ℓ Pt w hw) c) := by
    induction c with
    | ret _ | sample _ _ => trivial
    | query _ _ => exact hc
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hc.1, ih2 hc.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc
  refine compSafeAt_of_queriesIn
    (U₀ := fun g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).Tag =>
      match g with | .inl (.inr (.inr _)) => False | _ => True)
    (fun g _ hg => by
      rcases g with (o | ⟨_, hs⟩ | _) | r <;> [trivial; exact nomatch hs; exact hg.elim; trivial])
    _ (queriesIn_inlR_aux _ (padRestL ℓ Pt (WireG ℓ) fsCov) _
      (queriesIn_liftC (fun _ hs => nomatch hs) _
        (compOps_tbl_true (fsTblAdv ℓ Pt C encT (WireG ℓ)) (fun _ => trivial) _) hrc))

private theorem lWireQuery_safeAt {w : ℕ} {hw : 0 < w} (idOf : Party → IdentityKey)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    (g : OTCCATag) {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (haE : ExprOps IsInlOp aE)
    (e₂ : Expr (atomicFsOps ℓ Pt C encT) Γ (match g with
      | .enc => .prod ReductionDsl.wireSignalHdrT ReductionDsl.PlainT
      | .dec => .prod (ReductionDsl.B 32) ReductionDsl.U64)) :
    let e₁ : Expr (atomicFsOps ℓ Pt C encT) Γ (ReductionDsl.B 66) :=
      .letE aE (Expr.wkTop1 (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero))))))
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (.bind (.ret (show Expr _ _ ((wireOtccaTargetIfaceR ℓ Pt w hw).dom g) from
            match g, e₂ with | .enc, e₂ => .pair e₁ e₂ | .dec, e₂ => .pair e₁ e₂))
            (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) g (.var .zero))))) := by
  intro e₁
  have hq₁ : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) e₁ = true :=
    qFree_fsTblAdv_of_isInl (WireG ℓ) e₁
      ⟨haE, (exprOps_renameM _ _).2 ⟨⟨trivial, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩
  have he₁_len : ∀ ρ : Env Γ, (e₁.eval ρ).length = 66 := fun ρ => by
    dsimp only [e₁, Expr.eval]; rw [Expr.wkTop1_eval, lIdsExpr_eval]; exact lIds_toList_length idOf _
  cases g with
  | enc =>
    refine ⟨compSafeAt_inlR_liftE_lWire A (.pair e₁ e₂),
      Or.inr (BindQueryVar0.mk (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
        (.inl (.inr (.inr .enc))) _ fun ρ ⟨ad, y⟩ hx => by
          have hfst := gsupp_inlR_liftE_pair_fst (wireOtccaTargetIfaceR ℓ Pt w hw)
            (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
            (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw)) (padRestL ℓ Pt (WireG ℓ) fsCov) A e₁ e₂ hq₁ ρ (ad, y) hx
          exact (congrArg List.length (show ad = e₁.eval ρ from hfst)).trans (he₁_len ρ))⟩
  | dec =>
    refine ⟨compSafeAt_inlR_liftE_lWire A (.pair e₁ e₂),
      Or.inr (BindQueryVar0.mk (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
        (.inl (.inr (.inr .dec))) _ fun ρ ⟨ad, y⟩ hx => by
          have hfst := gsupp_inlR_liftE_pair_fst (wireOtccaTargetIfaceR ℓ Pt w hw)
            (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
            (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw)) (padRestL ℓ Pt (WireG ℓ) fsCov) A e₁ e₂ hq₁ ρ (ad, y) hx
          exact (congrArg List.length (show ad = e₁.eval ρ from hfst)).trans (he₁_len ρ))⟩

omit [BitCodec Pt] in
private def swCondOpB [DecidableEq Pt] (idOf : Party → IdentityKey) :
    (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1).Op → Bool
  | .inl .saltOf | .inl .eqSalt | .inr (.inl .saltOf) | .inr (.inl .eqSalt) => true
  | _ => false

omit [BitCodec Pt] in
private theorem exprOps_swCond_inl [DecidableEq Pt] (idOf : Party → IdentityKey)
    (o : (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1).Op)
    (ho : swCondOpB (C := C) (encT := encT) idOf o = true) :
    ExprOps IsInlOp ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).opMacro o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
    simp only [swCondOpB, Bool.false_eq_true] at ho
  · trivial
  · exact ⟨rfl, trivial, trivial⟩
  · trivial
  · exact ⟨rfl, trivial, trivial⟩

omit [BitCodec Pt] in
private theorem qFree_compilePureExpr_of_swCond [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (e : Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t)
    (he : exprOpsB (swCondOpB (C := C) (encT := encT) idOf) e = true) :
    qFree (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) e) = true :=
  qFree_fsTblAdv_of_isInl (WireG ℓ) _
    (exprOps_compilePureExpr_on (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
      (exprOps_swCond_inl idOf) e (exprOps_of_exprOpsB _ e he))

omit [BitCodec Pt] in
private def isIdsOp [DecidableEq Pt] (idOf : Party → IdentityKey) :
    (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1).Op → Bool
  | .inr (.inr .idsOf) => true
  | _ => false

omit [BitCodec Pt] in
private def isIdsHeadB [DecidableEq Pt] (idOf : Party → IdentityKey) :
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} →
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} →
    Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t → Bool
  | _, _, .op o aE => isIdsOp idOf o && exprOpsB (swCondOpB (C := C) (encT := encT) idOf) aE
  | _, _, _ => false

omit [BitCodec Pt] in
private def isIdsPairB [DecidableEq Pt] (idOf : Party → IdentityKey) :
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} →
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} →
    Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t → Bool
  | _, _, .pair e₁ _ => isIdsHeadB idOf e₁
  | _, _, _ => false

omit [BitCodec Pt] in
private def IsCompiledIds (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} :
    (t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) →
    Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t) → Prop
  | .base .idKeys, e₁' =>
    ∃ aE : Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx swBaseTy Γ) ReductionDsl.slotAdT,
      ExprOps IsInlOp aE ∧
      e₁' = .letE aE (Expr.wkTop1 (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero))))))
  | _, _ => False

omit [BitCodec Pt] in
private theorem isIdsHeadB_sound [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (e₁ : Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t)
    (h : isIdsHeadB (C := C) (encT := encT) idOf e₁ = true) :
    IsCompiledIds (C := C) (encT := encT) idOf t
      (compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) e₁) := by
  cases e₁ with
  | op o aE =>
    simp only [isIdsHeadB, Bool.and_eq_true] at h
    rcases o with _ | (_ | (_ | _ | _ | _))
    · exact nomatch h.1
    · exact nomatch h.1
    · exact ⟨compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) aE,
        exprOps_compilePureExpr_on (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
          (exprOps_swCond_inl idOf) aE (exprOps_of_exprOpsB _ aE h.2), rfl⟩
    · exact nomatch h.1
    · exact nomatch h.1
    · exact nomatch h.1
  | _ => exact nomatch h

omit [BitCodec Pt] in
private def IsCompiledIdsPair (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} :
    (t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) →
    Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t) → Prop
  | .prod (.base .idKeys) t₂, e' =>
    ∃ (aE : Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx swBaseTy Γ) ReductionDsl.slotAdT)
      (e₂' : Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t₂)),
      ExprOps IsInlOp aE ∧
      e' = .pair (.letE aE (Expr.wkTop1 (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero))))))) e₂'
  | _, _ => False

omit [BitCodec Pt] in
private theorem isIdsPairB_sound [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (e : Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t)
    (h : isIdsPairB (C := C) (encT := encT) idOf e = true) :
    IsCompiledIdsPair (C := C) (encT := encT) idOf t
      (compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) e) := by
  cases e with
  | @pair _ t₁ t₂ e₁ e₂ =>
    simp only [isIdsPairB] at h
    have h₁ := isIdsHeadB_sound (C := C) (encT := encT) idOf e₁ h
    rcases t₁ with b | _ | _ | _ | _ | _ | _ | _ <;> try exact h₁.elim
    cases b <;> try exact h₁.elim
    obtain ⟨aE, haE, heq⟩ := h₁
    exact ⟨aE, compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) e₂, haE,
      congrArg (fun x => Expr.pair x _) heq⟩
  | _ => exact nomatch h

omit [BitCodec Pt] in
private def lWireCompSafeB [DecidableEq Pt] (idOf : Party → IdentityKey) :
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} →
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} →
    Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (CryptoGames.AEAD.Costed.wireRedIface Pt ℓ) Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .sample _ _ => true
  | _, _, .bind c k => lWireCompSafeB idOf c && lWireCompSafeB idOf k
  | _, _, .ite b c d =>
    exprOpsB (swCondOpB (C := C) (encT := encT) idOf) b &&
      (lWireCompSafeB idOf c && lWireCompSafeB idOf d)
  | _, _, .caseOpt e n s =>
    exprOpsB (swCondOpB (C := C) (encT := encT) idOf) e &&
      (lWireCompSafeB idOf n && lWireCompSafeB idOf s)
  | _, _, .caseSum e l r =>
    exprOpsB (swCondOpB (C := C) (encT := encT) idOf) e &&
      (lWireCompSafeB idOf l && lWireCompSafeB idOf r)
  | _, _, .query _ e => isIdsPairB idOf e
  | _, _, _ => false

private theorem compSafeAt_lWireComp [DecidableEq Pt] {w : ℕ} (hw : 0 < w)
    (idOf : Party → IdentityKey)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (c : Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (CryptoGames.AEAD.Costed.wireRedIface Pt ℓ) Γ t)
    (hc : lWireCompSafeB (C := C) (encT := encT) idOf c = true) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw)
            (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) c)))) := by
  induction c with
  | ret _ => exact compSafeAt_inlR_liftE_lWire A _
  | sample s _ =>
    refine compSafeAt_renameM_of_queriesIn_nonWire A _ ⟨trivial, ?_⟩
    rcases s with e0 | (_ | _ | e0)
    · exact nomatch e0
    · trivial
    · trivial
    · exact nomatch e0
  | bind _ _ ihc ihk =>
    simp only [lWireCompSafeB, Bool.and_eq_true] at hc
    exact ⟨ihc hc.1, Or.inl (ihk hc.2)⟩
  | ite b _ _ ihc ihd =>
    simp only [lWireCompSafeB, Bool.and_eq_true] at hc
    have hq := qFree_compilePureExpr_of_swCond (C := C) (encT := encT) idOf b hc.1
    simp only [compilePureComp, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ihc hc.2.1, ihd hc.2.2⟩
  | caseOpt e _ _ ihn ihs =>
    simp only [lWireCompSafeB, Bool.and_eq_true] at hc
    have hq := qFree_compilePureExpr_of_swCond (C := C) (encT := encT) idOf e hc.1
    simp only [compilePureComp, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ihn hc.2.1, ihs hc.2.2⟩
  | caseSum e _ _ ihl ihr =>
    simp only [lWireCompSafeB, Bool.and_eq_true] at hc
    have hq := qFree_compilePureExpr_of_swCond (C := C) (encT := encT) idOf e hc.1
    simp only [compilePureComp, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ihl hc.2.1, ihr hc.2.2⟩
  | query g e =>
    simp only [lWireCompSafeB] at hc
    have hp := isIdsPairB_sound (C := C) (encT := encT) idOf e hc
    cases g with
    | enc =>
      obtain ⟨aE, e₂', haE, heq⟩ := hp
      change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
        (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
          (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.bind (.ret (compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) e))
              (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) .enc (.var .zero)))))
      rw [heq]; exact lWireQuery_safeAt idOf A .enc aE haE e₂'
    | dec =>
      obtain ⟨aE, e₂', haE, heq⟩ := hp
      change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
        (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
          (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.bind (.ret (compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) e))
              (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) .dec (.var .zero)))))
      rw [heq]; exact lWireQuery_safeAt idOf A .dec aE haE e₂'
  | _ => exact nomatch hc

/-- **Unconditional `CompSafeAt` on all three phases of lifted re-sampled `lWireRed`.** -/
theorem lWireRedR_safeAt [DecidableEq Pt] {w : ℕ} (hw : 0 < w)
    (idOf : Party → IdentityKey) (qR : ℕ)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw)
        (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)
    CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.init ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.handle ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.finish := by
  intro R
  have hcases :
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed =
        fsLWireRedAtomic C ℓ encT idOf qR ∨
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed =
        (fsCostedRedsBoundedWitness C protoSignalCodec ℓ encT idOf).lWireRed := by
    dsimp only [fsCostedRedsInst]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)).init ∧
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)).handle ∧
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)).finish
  rcases hcases with hR | hR <;> rw [hR]
  · exact ⟨compSafeAt_lWireComp hw idOf A _ rfl,
      compSafeAt_lWireComp hw idOf A _ rfl,
      compSafeAt_lWireComp hw idOf A _ rfl⟩
  · exact ⟨trivial, trivial, trivial⟩

/-- **Closed macro-free `RedGenOK1 35` for lifted re-sampled `lWireRed`** under `RAMMacros.none`
and `fsEMF0 ℓ Pt C encT w` (`CompMFTable.compEMF` alone, zero extra pure-op tables!), from
site-relativized `QueryCodeOKAt … lWireAd66 qc`! -/
theorem lWireRedR_gen [DecidableEq Pt] {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192) {M : RAMMacros}
    [BitCodec (Σ g : (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w (by omega))).Tag,
      ((fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w (by omega))).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w (by omega))).Tag,
      ((fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w (by omega))).dom g).denote),
      (wireSpec (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w (by omega)))).Range q)]
    (idOf : Party → IdentityKey) (qR : ℕ)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w (by omega))))
    (qc : QueryCode (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w (by omega))))
    (hqc : QueryCodeOKAt (O := atomicFsOps ℓ Pt C encT) w M sEnc A 35
      (lWireAd66 (C := C) (encT := encT)) qc) :
    RedGenOK1 35 w M sEnc A (fsEMF0 ℓ Pt C encT w)
      (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w (by omega)) qc concreteCompMapCfmCode)
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w (by omega))
        (reSampR (fsSampFn ℓ Pt w (by omega))
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)) := by
  have hO := lWireRedR_ops0 (ℓ := ℓ) C encT idOf (w := w) (by omega) qR
  obtain ⟨hS_init, hS_hdl, hS_fin⟩ := lWireRedR_safeAt (C := C) (encT := encT) (w := w)
    (by omega) idOf qR A
  have hExpr := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (he : ExprOps fsOpB0 e) =>
    compileExpr_sumInl_okOn (O₂ := _) (M := M) (enc := sEnc) (compEMF ℓ Pt w)
      (compEMF_extOKOn_opB ℓ Pt w 35 hw (by omega) M) (by omega) (by omega) e he
  have hsc := fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ)
    (qc := inferInstance) (ac := inferInstance) (M := M) hw A rfl
  have hmc := concreteCompMapCfmCode_ok (O := atomicFsOps ℓ Pt C encT)
    (w := w) (M := M) (enc := sEnc) (A := A) (B := 35) (by omega)
  exact
    { init := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr hsc hqc hmc (by omega) hS_init hX hO.1
      handle := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr hsc hqc hmc (by omega) hS_hdl hX hO.2.1
      finish := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr hsc hqc hmc (by omega) hS_fin hX hO.2.2 }

end LWireRetract

end Computational.Proofs.WordRAM.Session.FsExtCode

