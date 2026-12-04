/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.WireFormats97  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Closed `memOK` (`touched < bankSize`) & `RAMPhaseHaltsStepAt` Assembly for Session (`SessionTouchedClose`, TCH-2)

Untrusted, strictly additive proofs-only module discharging Session's `RAMPhaseHaltsStepAt` /
`memOK : ∀ a ∈ s, a < bankSize` (`bankSize = 2 ^ (w - 4)`) obligations across all Session compiler
lanes (`SC4` `SpkOuterCoinSim`, `SC2` `FsSimW` / `FsCodeDefs`, `SC3` `Fig8SimBridge`, `AR`
`OuterDFDeliverForgeLift`, and `SC1` `BankedChainStages` / `ChainLink`):

1. **Unconditional `SpqrStateSplitInline`, `sessPureExtCode`, `sessSpqrExtCode`, & `fsEMF0` /
   `fsEMF` `ExtOKOnT` / `GenOKT` / `GenOKCHT` (§1):**
   * `spqrStateSplitInline97`: unconditional `SpqrStateSplitInline ℓ Pt w` across `RAMWordWindow w`
     (`64 ≤ w ≤ 192`) via `InlineSpqrStateSplit.atomicSpqrStateSplitTbl_bnd0`.
   * Closed `GenOKT` / `GenOKCHT` at `B = 35`, `64 ≤ w` across `sessPureExtCode`
     (`ExprComp.compEMF_extOKOnT_opB_closed`), `sessSpqrExtCode`
     (`WireFormats97.sessSpqrExtCode_extOKOnT`), `fsEMF0`, and `fsEMF … (atomicSignalMsgParseTbl ℓ Pt w)`
     (`Inline.SignalMsgParse.atomicSignalMsgParseTbl_OKT`).
2. **Session Deserializer, Sampler, & Sharp Per-Tag `QueryCode` Touched Closers (`DesOKT`,
   `SampCodeOKHT`, `PrimOKCHT`, `QueryCodeOKOnHT`, `ExtOKCHaltOn`) (§2):**
   * `sLayPt_phaseDesOKT_of_fits`: upgrades `SpkExtCode.sLayPt_phaseDesOK_of_fits` to `DesOKT`.
   * `preReSampAtomicSampCode_ok35HT`, `fsAdvSampCode_ok35HT`, `fsCoinSampCode_ok35HT`: closed
     `SampCodeOKHT` at `B = 35`, `64 ≤ w` via `Samplers.atomicSampCodeR_ok35HT'`.
   * `nativeQueryPrimOKNPt_cap_HT`: upgrades `SpkSessQuery.nativeQueryPrimOKNPt_cap` (sharp per-tag
     `capf g`) to `PrimOKCHT P`.
   * `sessBasePtPrfQueryCode_okOnHT` & `sessCoinBaseQueryCode_okOnHT` (+ `ExtOKCHaltOn`): closed on
     all flat tags (and all tags given `NSerIT` on `.spqrChainAddEpoch`).
3. **`WireIso` Pullback, `ShortAnsNonemptyAt` Across Session Leaf Oracles, & Closed Challenger-Level
   `< B ≤ bankSize` Phase & `RAMPhaseHaltsStepAt` Closers (`nativeRC` & `nativeRC2`) (§3):**
   * `touched_wireIso_sess` (covering both `WireIso.ofBij` and `WireIso.ofSurj`) &
     `shortAnsNonemptyAt_sessPrim*` across `sessPrimSpec` + `PtPrfGA`, `CkaGA`, `PrngGA`,
     `SaltPrfGA`, `WireGA`, and `SessGA`.
   * Closed 1-stage `nativeRC` (`initPCN`, `handlePCN`, `finishPCN`) and 2-stage `nativeRC2`
     (`initPCN`, `prePCN`, `cdPCN`, `resPCN`, `handlePCN`, `fin2PCN`) challenger-level `< B` touched
     bounds and bundled `RAMPhaseHaltsAt` → `RAMPhaseHaltsStepAt` (`memOK := · < bankSize`)
     upgraders via `NativePhase.*PCN_touched_where` and `ramPhaseHaltsAt_to_ramPhaseHaltsStepAt`.
4. **Session `bankSize = 2 ^ (w - 4)` `> 4×` Headroom Theorems (§4):**
   * `sessionRAMTimeMax_four_mul_lt_bankSize` and `sessionTimeH_four_mul_lt_bankSize`: prove
     unconditionally from `64 ≤ w` and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n` (and from
     `RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n)`) that
     `4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) < 2 ^ (w - 4)`.
5. **Machine-Checked Regime A (`w = 64, q ≤ 138`) & Regime B (`w = 192, n = 2 ^ 130`) `> 4×` Slack
   Satisfiability Witnesses (§5):**
   * `sessionTouched_witness_regimeA_w64` (`w = 64, q = 138, n = 2 ^ 20`),
     `sessionTouched_witness_regimeA_w64_timeH` (`w = 64, q = 4, n = sessionWireMin`), and
     `sessionTouched_witness_regimeB_w192_n130` (`w = 192, q = 138, n = 2 ^ 130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedClose

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (CkaGA PrngGA PtPrfGA SaltPrfGA SessGA SessPrimBundle WireGA
  ckaAnsBudget prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessPrimAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound sessionTimeH sessionWireMin wireAnsBudget)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessPrimQuery sessPrimImpl sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum linkOverhead packBits ramQueryIOK ramRunPhase ramTime ramTime0 ramTimeK
  wordBits wordsFor writeWords)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSpqrKemOp Comp CostedReduction Env
  Expr GameCodec Iface Ops Sig TwoStageCostedReduction Ty atomicFsOps atomicPureOps
  atomicSessionOps atomicSig extractPtPrfBaseIface)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK desPrologue desPrologue_exec)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compMFOpB compMFOpB_covers compMFTbl
  compSz)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode blockAt_cast compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_covers_signalMsgParse)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr Slots gsupp numRegs regFp regHp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK desStore_facts
  fits_mono pairLoadCode regC regLen regOut regSt regT regX serPreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre aEnc envHead envHead_cons framePre_head
  qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  unpackWords_writeWords_take wordsAt_writeWords)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_spec)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesSlope (keep_regSt)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits grpOpDomSer grpOpDomSer_bits layNoNatTag
  lawful_wireBij_domCodec ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13
  samplePtDomSer samplePtDomSer_bits sEnc_eq_aEnc spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat
  symOpDomSer symOpDomSer_bits valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (cka_shortAnsAt_all prng_shortAnsAt_all
  ptPrf_shortAnsAt_all saltPrf_shortAnsAt_all sessPrimImpl_shortAnsAt shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Session.AbstractBridge (ramWidthOK_sessionRAMTimeMax_of_timeH)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits reSampQC sessTag_primOKC_at
  sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN nativeRC2 prePCN resPCN)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsCoinSampCode fsEMF fsEMF0
  fsOpB fsOpB0 fsPureOpB)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (reSampEC sessBaseIface
  sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinBaseWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SpkCompile (coin_prim_domain extractPtPrfBaseWireBij
  ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC
  preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq
  sLayPtPhaseDesCode sLayPtPhaseDesLen sLayPt_phaseDesOK_of_fits sessLiftOpPred sessPureExtCode)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SpqrStateSplitInline)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry nativeQueryPrimOKNPt_cap
  sessBasePtPrfAnsPred sessBasePtPrfCap sessBasePtPrfCap_le sessBasePtPrfQueryCode
  sessBasePtPrf_adm sessBasePtPrf_pair_split sessCoinBaseAnsPred sessCoinBaseCap sessCoinBaseCap_le
  sessCoinBaseQueryCode sessCoinBase_adm sessCoinBase_pair_split spkOpCap spkSessDelta spkSessDst
  spkSessFB spkSessHB spkSessTD spkSessTS)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched ExtOKOnT
  GenOKT InlineTbl.OKT InlineTbl.orElse_OKT InstrTouchedBelow InstrsTouchedBelow
  blockExitsTouched_of_det blockExitsTouched_seq_of_left isSimpleAll simple_blockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT ExtOKCHaltOn GenOKCHT PrimOKCHT QueryCodeOKOnHT
  blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq
  simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn
  compEMF_extOKOnT_opB_closed compileExpr_okOnT inlineE_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT SerFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT NSerIT ndes_desFOKNT'
  nwSer_serFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT codeQueryN_haltTouched_at
  curveOpDomSer_t extractPtPrfChalSer_t grpOpDomSer_t lenGuardTagOK_HT ptDecDomSer_t ptEncDomSer_t
  queryAfterHead_exitsHT queryTailN_exitsHT sLayPt_desFOKNT_of_fits samplePtDomSer_t
  spqrFlatOpDomSer_t symOpDomSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables (compMFTbl_OKT extOKOnT_mono_pred)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse (atomicSignalMsgParseTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT
  (atomicSpqrStateSplitTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT cdPCN_touched_where
  fin2PCN_touched_where finishPCN_touched_where handlePCN_touched_where initPCN_touched_where
  prePCN_touched_where ramPhaseHaltsAt_to_ramPhaseHaltsStepAt ramRunHaltsAt_mono_post
  resPCN_touched_where)
open Computational.Proofs.WordRAM.Compile.Touched.WireFormats97 (compileComp_of_exprGenHT
  compileComp_sessPureExtCode_okHT compileComp_sessSpqrExtCode_okHT compileExpr_sessPureExtCode_okT
  compileExpr_sessSpqrExtCode_okT compileExpr_sumInl_genOKT sessSpqrExtCode_extOKOnT)

private theorem hw_35 {w : ℕ} (hWin : RAMWordWindow w) : 23 * w + 30 ≤ 128 * 35 := by
  have := hWin.2; omega

/-! ## §1. Closed Inline Pure-Op Tables & `ExtOKOnT` / `GenOKT` / `GenOKCHT` Across Session `ExtCode`s -/

section SessionExtCodes

/-- **Unconditional `SpqrStateSplitInline` witness** across `RAMWordWindow w` (`64 ≤ w ≤ 192`),
instantiated with `atomicSpqrStateSplitTbl ℓ Pt w`. -/
@[expose] def spqrStateSplitInline97 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ}
    (hWin : RAMWordWindow w) : SpqrStateSplitInline ℓ Pt w where
  tbl := atomicSpqrStateSplitTbl ℓ Pt w
  ok := atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hWin.1
  covers := atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w
  bnd :=
    (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hWin.1 (Nat.le_refl w) (compSz ℓ Pt w)
      (fun _ => Nat.le_refl _)).mono
      (fun o v =>
        Nat.add_le_add
          (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384))
          (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384)))
      (by decide : 7 ≤ 32)
      (by decide : 4221 ≤ 32768)
      (fun _ => Nat.zero_le _)

theorem sessSpqrExtCode_genOKT_35 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (M : RAMMacros)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOKT w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) 35
      (compileExpr w
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprLen
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprReq
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprExtra
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) e) e :=
  sessSpqrExtCode_extOKOnT hWin.1 (by decide) (hw_35 hWin) e he

/-- Closed `GenOKCHT P` at `B = 35` across `RAMWordWindow w` for `sessPureExtCode`. -/
theorem compileComp_sessPureExtCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hWin : RAMWordWindow w) {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (hEC : ExtOKCHaltOn P Uq w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) A 35
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t}
    {X : Env Γ → ℕ}
    (hX : CompXB A (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => compMFOpB o = true)) cm)
    (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) A 35
      (compileComp w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm)
      (compLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm)
      (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm) X cm :=
  compileComp_sessPureExtCode_okHT P EC hEC hWin.1 (by decide) (hw_35 hWin) hX hO hQ

/-- Closed `GenOKCHT P` at `B = 35` across `RAMWordWindow w` for `sessSpqrExtCode` instantiated
with `atomicSpqrStateSplitTbl ℓ Pt w` (`(spqrStateSplitInline97 ℓ Pt hWin).tbl`). -/
theorem compileComp_sessSpqrExtCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hWin : RAMWordWindow w) {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (hEC : ExtOKCHaltOn P Uq w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) A 35
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t}
    {X : Env Γ → ℕ}
    (hX : CompXB A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => pureOkOpB o = true)) cm)
    (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) A 35
      (compileComp w
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC cm)
      (compLen
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC cm)
      (compReq
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC cm)
      X cm :=
  compileComp_sessSpqrExtCode_okHT P (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OKT ℓ Pt w 35 hWin.1)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w)
    EC hEC hWin.1 (by decide) (hw_35 hWin) hX hO hQ

/-- `ExtOKOnT` across `fsPureOpB` (`compMFOpB` + `.signalMsgParse`) on
`inlineE ((compMFTbl ℓ Pt w).orElse sigParseTbl)`. -/
theorem fsPureMFTbl_extOKOnT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w B : ℕ) (hw : 64 ≤ w)
    (hB : 28 ≤ B) (M : RAMMacros) (sigParseTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B sigParseTbl)
    (hCov : sigParseTbl.Covers .signalMsgParse) :
    ExtOKOnT (fun o => fsPureOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse sigParseTbl)) := by
  have hCovers : ∀ o : AtomicPureOp, fsPureOpB o = true →
      ((compMFTbl ℓ Pt w).orElse sigParseTbl).Covers o := by
    intro o hp
    cases o with
    | signalMsgParse => exact InlineTbl.orElse_covers (Or.inr hCov)
    | _ => exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw _ hp))
  exact extOKOnT_mono_pred
    (inlineE_extOKOnT ((compMFTbl ℓ Pt w).orElse sigParseTbl)
      (InlineTbl.orElse_OKT (compMFTbl_OKT ℓ Pt w B hw) hOKT) hB)
    hCovers

/-- Unconditional `ExtOKOnT` across `fsPureOpB` on
`inlineE ((compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w))` (`64 ≤ w`, `28 ≤ B`). -/
theorem fsPureMFTbl97_extOKOnT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w B : ℕ) (hw : 64 ≤ w)
    (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => fsPureOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w))) :=
  fsPureMFTbl_extOKOnT ℓ Pt w B hw hB M (atomicSignalMsgParseTbl ℓ Pt w)
    (atomicSignalMsgParseTbl_OKT ℓ Pt w B hw)
    (atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w)

/-- Closed `GenOKT` for `fsEMF0 ℓ Pt C encT w` across `fsOpB0` (`64 ≤ w`). -/
theorem compileExpr_fsEMF0_okT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros}
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (he : ExprOps fsOpB0 e) :
    GenOKT w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) B
      (compileExpr w (fsEMF0 ℓ Pt C encT w) e)
      (exprLen (fsEMF0 ℓ Pt C encT w) e)
      (exprReq (fsEMF0 ℓ Pt C encT w) e)
      (exprExtra (fsEMF0 ℓ Pt C encT w) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sumInl_genOKT (compEMF ℓ Pt w)
    (fun e₀ he₀ =>
      compileExpr_okOnT (compEMF ℓ Pt w) (compEMF_extOKOnT_opB_closed ℓ Pt w B hw64 hB M)
        hB hw e₀ he₀)
    e he

/-- Closed `GenOKT` for `fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)` across all `fsOpB`
ops of all 9 FS reductions (`64 ≤ w`). -/
theorem compileExpr_fsEMF97_okT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros}
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (he : ExprOps fsOpB e) :
    GenOKT w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) B
      (compileExpr w (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) e)
      (exprLen (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) e)
      (exprReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) e)
      (exprExtra (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sumInl_genOKT
    (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w)))
    (fun e₀ he₀ =>
      compileExpr_okOnT _ (fsPureMFTbl97_extOKOnT ℓ Pt w B hw64 hB M) hB hw e₀ he₀)
    e he

theorem compileComp_fsEMF97_okHT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (hEC : ExtOKCHaltOn P Uq w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) A B
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm X)
    (hO : CompOps fsOpB cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) A B
      (compileComp w (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm)
      (compLen (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm)
      (compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm) X cm :=
  compileComp_of_exprGenHT P (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC
    (fun e he => compileExpr_fsEMF97_okT hw64 hB hw e he) hEC hB hX hO hQ

end SessionExtCodes

/-! ## §2. Session Deserializer, Sampler, & Sharp Per-Tag `QueryCode` Touched Closers -/

section SessionDesSampQueries

private theorem desPrologueQ_isSimpleAll :
    isSimpleAll (desPrologue ++ [.const regQ 0]) = true := rfl

private theorem desPrologueQ_instrsTouchedBelow (B : ℕ) (c : RAMCfg numRegs) (h0 : 0 < B) :
    InstrsTouchedBelow B (desPrologue ++ [.const regQ 0]) c := by
  simp [desPrologue, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    regC, regT, regQ]
  exact h0

private theorem desPrologueQ_exec (c : RAMCfg numRegs) :
    (execs (desPrologue ++ [.const regQ 0]) c).data.regs regC = 1 ∧
    (execs (desPrologue ++ [.const regQ 0]) c).data.regs regT = c.data.mem 0 ∧
    (execs (desPrologue ++ [.const regQ 0]) c).data.regs regQ = 0 ∧
    (execs (desPrologue ++ [.const regQ 0]) c).data.regs regHp = c.data.regs regHp ∧
    (execs (desPrologue ++ [.const regQ 0]) c).data.mem = c.data.mem := by
  simp [desPrologue, execs, exec, RAMData.set, Function.update, regC, regT, regQ, regHp]

/-- **Closed `DesOKT` for `sLayPtPhaseDesCode`** on any `adm` + `layNoNatTag` Session type
(upgrades `SpkExtCode.sLayPt_phaseDesOK_of_fits` to `MacroWord.DesOKT`). -/
theorem sLayPt_phaseDesOKT_of_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ)
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
          (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      Fits w bs.length ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (sLayPtPhaseDesCode ℓ Pt w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      p o (sLayPtPhaseDesLen ℓ Pt w hw t (adm_noTbl t ha)) HB T t In := by
  refine ⟨sLayPt_phaseDesOK_of_fits hw hPt t ha hno M p o HB T In hIn hT3 hc, fun bs v hin => ?_⟩
  have hTb := (hIn bs v hin).2.2
  have hpro0 : BlockAt p o desPrologue := hc.left
  have hrest : BlockAt p (o + 3)
      ([.const regQ 0] ++ sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [desPrologue] using hc.right
  have h0 : BlockAt p (o + 3) [.const regQ 0] := hrest.left
  have hD : BlockAt p (o + 4) (sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [Nat.add_assoc] using hrest.right
  have hproQ : BlockAt p o (desPrologue ++ [RAMInstr.const regQ 0]) := by
    intro i hi
    by_cases hlt : i < 3
    · rw [hpro0 i hlt, List.getElem?_append_left hlt]
    · have hi3 : i = 3 := by simp [desPrologue] at hi; omega
      subst hi3
      simpa [desPrologue] using h0 0 (by simp)
  have hFOKNT : DesFOKNT (spec := spec) w M
      (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) p (o + 4)
      (sLayPtDesLen w hw t (adm_noTbl t ha)) HB regC regQ regT regX (· = regSt) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs' v' => bs' = layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
        (sLayPt ℓ Pt t (adm_noTbl t ha)) v' ∧ Fits w bs'.length) :=
    ndes_desFOKNT' (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p
      (o + 4) HB regC regQ regT regX (· = regSt) _ nwRegs_regC_regQ regX_ne_regHp keep_regSt
      (fun _ u ⟨hbs, hf⟩ =>
        ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha u,
         valFitsW_of_layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) hno u (hbs ▸ hf)⟩)
      hD
  have hS1 := block_mono (straight_spec (spec := spec) w M p
      (desPrologue ++ [RAMInstr.const regQ 0]) o hproQ)
    (Pre' := DesPre w HB T bs)
    (fun c _ hc' => by
      have h1 : Fits w 1 := fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc'.2.2.2.2
      have h0f : Fits w 0 := fits_mono (Nat.zero_le 1) h1
      simp +decide [desPrologue, SafeAll, Safe, h0f, h1])
    (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 4 (DesPre w HB T bs)
      (fun c => c.data.regs regHp + T) := by
    simpa [show (desPrologue ++ [RAMInstr.const regQ 0]).length = 4 from rfl] using
      (simple_blockExitsTouched (spec := spec) (w := w) (M := M) (p := p)
        (desPrologue ++ [RAMInstr.const regQ 0])
        (Pre := DesPre w HB T bs) (B := fun c => c.data.regs regHp + T)
        hproQ desPrologueQ_isSimpleAll
        (fun c _ hc' => desPrologueQ_instrsTouchedBelow _ c
          (by have := hc'.2.2.1; have := hc'.2.2.2.1; omega))).toBlockTouched
  have hin0 : bs = layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧ Fits w bs.length :=
    ⟨(hIn bs v hin).1, (hIn bs v hin).2.1⟩
  obtain ⟨g2, hg2⟩ := hFOKNT.1 [] bs v hin0
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 4)
      (sLayPtDesLen w hw t (adm_noTbl t ha))
      (DesFPreN w HB regC regQ regT
        (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length) [] bs)
      (fun d => d.data.regs regHp + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length) :=
    blockExitsTouched_of_det hg2
      (fun d hpc hd => (hFOKNT.2 [] bs v hin0) (d.time + _) d (g2 d) ⟨hpc, hd⟩
        (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  have hSeq := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨hm, hpk, h0pos, hHB, hF⟩ _ h'
    rw [h']
    obtain ⟨hC, hTr, hQ0, hHp, hmem⟩ := desPrologueQ_exec c
    refine ⟨⟨hQ0, ?_, ?_, ?_, h0pos, by rw [hHp]; exact hHB,
      by rw [hHp]; exact fits_mono (by omega) hF⟩, by rw [hHp]; omega⟩
    · rw [hTr, hm 0 (by omega)]; rfl
    · intro k hk
      simp only [List.nil_append] at hk ⊢
      rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]
      simp [List.getElem?_eq_getElem hk]
    · simp only [List.nil_append]; rw [hC, hHp]; omega)).toBlockTouched
  have hlen_eq : sLayPtPhaseDesLen ℓ Pt w hw t (adm_noTbl t ha) =
      4 + sLayPtDesLen w hw t (adm_noTbl t ha) := by
    simp [sLayPtPhaseDesLen]; omega
  rw [hlen_eq]
  exact hSeq

/-- Closed `SampCodeOKHT` at `B = 35`, `64 ≤ w` for `fsAdvSampCode`. -/
theorem fsAdvSampCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    [BitCodec (Σ g : (Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J).Tag,
      ((Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J).dom g).denote)]
    [BitCodec (Σ q : (Σ g :
        (Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J).Tag,
      ((Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J).dom g).denote),
      (wireSpec (Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J)).Range q)]
    (hw64 : 64 ≤ w) (M : RAMMacros)
    (P : ∀ q : (wireSpec
      (Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J)).Domain,
      (wireSpec _).Range q → Prop)
    (A : AnsPred (Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT W J))
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampCodeOKHT (O := atomicFsOps ℓ Pt C encT) P (w := w) (M := M)
      (enc := _root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) (A := A) 35
      (fsAdvSampCode ℓ Pt C encT W w (by omega) hJ) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT' (O := atomicFsOps ℓ Pt C encT) (M := M) P A hw64 hJ

/-- Closed `SampCodeOKHT` at `B = 35`, `64 ≤ w` for `fsCoinSampCode`. -/
theorem fsCoinSampCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    [BitCodec (Σ g :
        (Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)]
    [BitCodec (Σ q : (Σ g :
        (Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote),
      (wireSpec
        (Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q)]
    (hw64 : 64 ≤ w) (M : RAMMacros)
    (P : ∀ q : (wireSpec
      (Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain,
      (wireSpec _).Range q → Prop)
    (A : AnsPred
      (Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0)) :
    SampCodeOKHT (O := atomicFsOps ℓ Pt C encT) P (w := w) (M := M)
      (enc := _root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) (A := A) 35
      (fsCoinSampCode ℓ Pt C encT w hw0) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT' (O := atomicFsOps ℓ Pt C encT) (M := M) P A hw64 rfl

/-- Closed `SampCodeOKHT` at `B = 35`, `64 ≤ w` for `atomicSampCodeR` over `atomicSessionOps`
(discharges the `SampCodeOKHT` leg of `reSampEC_sessBase_eq`, `reSampEC_sessCoinBase_eq`, and
`reSampEC_sessRest_eq`). -/
theorem sessAtomicSampCodeR_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {hw0 : 0 < w} (hw64 : 64 ≤ w) (M : RAMMacros)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (A : AnsPred I)
    (hsmp : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) := by rfl) :
    SampCodeOKHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) P (w := w) (M := M)
      (enc := _root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) (A := A) 35
      (atomicSampCodeR (I := I) w hw0 hsmp) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT'
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (M := M) P A hw64 hsmp

open Classical in
/-- **Cap-sharp halt-aware touched bound for `QueryGN.codeQueryN`**: evaluates `tD` at the answer
suffix cap `cap` (`bs.length ≤ cap`) rather than `(aEnc I g x a).length ≤ L x`. -/
theorem codeQueryN_haltTouched_cap {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : ℕ} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : ℕ)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS
      (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ cap ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD cap + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ cap ∧
      aEnc I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hSer.1 x
  have hH_spec := det_seq (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, _⟩ := framePre_head hc
        obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1_safe _ c (fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact fits_mono (by omega) hfit⟩)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (qSeg1 (offs.headD 0))
    (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (B := fun c => c.data.regs regHp + Y) hB1 rfl
    (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc
      obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
      dsimp only [List.headD] at hk ⊢
      simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
        RAMBinOp.eval, Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
  have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h)
  have hH_tch := blockExitsHaltTouchedWhere_seq
    (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, _⟩ := framePre_head hc
        obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1_safe _ c (fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl)
    hB1_tch.toBlockHaltTouchedWhere hBS_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hc _ _ ⟨e1, _⟩ => by
      subst c₁
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact fits_mono (by omega) hfit⟩, by rw [hC]; omega⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
      c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (packBits w (qEnc I g x)).length ≤ tS x ∧
    0 < hb ∧ hb ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y)
  have hTail : ∀ a, P ⟨g, x⟩ a → A g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (4 + lS) + 1)
        (lG + 4 + lD + 3)
        (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length))
        (fun qc => qc.data.regs regC + (aEnc I g x a).length + tD (bsf a).length) :=
    fun a hPa ha => queryTailN_exitsHT hw g x a hPa ha hG hB3 hKD hD hB4 (bsf a)
      (hbsf a ha).1 (hbsf a ha).2.2
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH := queryAfterHead_exitsHT (PreQ := PreQ) (B := fun c => c.data.regs regHp + Y) x
    (by omega) hIQ
    (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
      rw [hQ, ← Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw]
      exact fits_mono (by omega) hF)
    (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => by
      obtain ⟨hwsl, _, rest, hdec⟩ := hOutX _ _ hO
      have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
        rw [hQ, ← Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw, hwsl]
      refine ⟨rest, ?_⟩
      unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec)
    (fun _ hc => hc.2.1)
    hG hTail
    (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha => by
      have h1 := hL a ha
      have h2 := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      rw [hQ, ← Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw, hC]
      exact ⟨by omega, by omega⟩)
    (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ _ ha => by
      have h1 := hL a ha
      have h2 := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      have h3 := hmD (hbsf a ha).2.1
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact fits_mono
          (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; exact hfd
      · rw [hne c a regC (by decide)]
        exact fits_mono
          (show c.data.regs regC + (aEnc I g x a).length + tD (bsf a).length ≤ _ by omega) hF
      · rw [hne c a regC (by decide)]; omega)
  let PreAll : RAMCfg numRegs → Prop := fun c =>
    FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := PreAll)
    hH_spec
    (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH
    (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
      subst c₂
      obtain ⟨-, hk⟩ := framePre_head hFP
      obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
        by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
        by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit⟩,
        by rw [hhp']⟩)
  rw [show lS + lG + lD + 12 = (4 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
  exact hAll.toBlockHaltTouchedWhere

/-- **Sharp per-tag `SpkSessQuery.nativeQueryPrimOKNPt_cap` upgraded to `PrimOKCHT P`!** -/
theorem nativeQueryPrimOKNPt_cap_HT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} (hw : 0 < w)
    (capf : I.Tag → ℕ) (g : I.Tag) (hcap : Fits w (capf g))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) regQ (I.dom g) [])
    (hS0 : NSerIT S0)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
            (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y)
    (hPA : ∀ x y, P ⟨g, x⟩ y →
      (layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
        (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y).length ≤ capf g) :
    PrimOKCHT (O := O) P w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
          (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g')
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capf g))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12) := by
  let A : AnsPred I := fun g' _ y =>
    (layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g'
  let A₀ : AnsPred I := fun g' _ y =>
    (layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g
  refine PrimOKCHT.of_primOKC
    (nativeQueryPrimOKNPt_cap (O := O) hw capf g hcap hPt hadm hno S0 hbits hdec hsplit)
    (fun Δ => ⟨fun ρ =>
      let Lx := (BitCodec.encode (⟨g, envHead ρ⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
      2 * (5 + S0.time (envHead ρ) + 5) + Lx + 4 +
        ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12,
      fun _ _ => le_rfl, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with
  | cons x ρ' =>
    simp only [envHead_cons]
    have hBS : BlockAt p (o + 4) (nwSerCode S0 regX (o + 4)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBG : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1)
        (pqLenGuardBlk (capf g) (o + (4 + (5 + S0.len + 5)) + 1)) := by
      have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.left.left.right
        (by simp [qSeg1, loadSlot, nwSerCode_length]; omega)
    have hBD : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))
          (o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4)) := by
      have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.right
        (by simp [qSeg1, qSeg3N, loadSlot, nwSerCode_length, pqLenGuardBlk_length]; omega)
    rw [show o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4 =
      o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4) by omega] at hBD
    have hGuard₀ : AGuardTagHT P w M A₀ g p (o + (4 + (5 + S0.len + 5)) + 1) 5 regQ regC regT
        (fun _ => 4) :=
      lenGuardTagOK_HT P
        (fun g' _ y =>
          (layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
            (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length)
        (fun _ _ _ => Iff.rfl)
        (fun g' x' y' => by
          unfold aEnc qEnc
          rw [hsplit g' x' y', List.length_append])
        hcap hBG (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPA
    exact codeQueryN_haltTouched_cap (A := A) (cap := capf g) (KeepD := (· = regFp)) P hw g
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length (capf g))
      (sLayPtDesCode_length w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)))
      serKeepN_regFp_regQ rfl hroom hblk x ρ' _
      (nwSer_serFOKT hw regQ_ge13 S0 hS0 M p (o + 4) hb regX hBS)
      (fun n ws ⟨hws, hn⟩ => by
        rw [hbits x] at hws hn
        obtain ⟨k, -, he⟩ := packBits_spec hw (qEnc I g x)
        refine ⟨congrArg List.length hws, hn, [], ?_⟩
        rw [hws, hn, show BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) = qEnc I g x
          from rfl, he]
        simpa using hdec x)
      (hGuard₀.iff_tag (fun _ _ => Iff.rfl))
      (sLayPt_desFOKNT_of_fits hw hPt (I.cod g) (hadm g) hno M p _ hb hBD)
      (fun y hy =>
        ⟨layEnc (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
          (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y,
         ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
      (L := fun z => (BitCodec.encode (⟨g, z⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g)
      (tG := fun _ => 4)
      (fun y hy => by
        unfold aEnc
        rw [hsplit g x y, List.length_append]
        exact Nat.add_le_add_left hy _)
      (ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w) le_rfl

@[expose] def sessBaseFlatTagB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool
  | .inl ⟨.inr o, _⟩ => spqrOpFlat o
  | _ => true

theorem sessBasePtPrfQueryCode_okOnHT_flat (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      P w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul
      (fun g => sessBaseFlatTagB g = true)
      (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let J_rs := reSampI
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
  have hDomLaw := ptPrf_primAdd_domain ℓ Pt hLaw
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hsplit := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g)
        (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
        regQ (J_rs.dom g) [])
      (hS0 : NSerIT S0)
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs) P
        w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
        (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (mkCapTagEntry
          (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt))
          w hw0 (g := g) (sessBasePtPrfCap ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).1
        (mkCapTagEntry
          (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt))
          w hw0 (g := g) (sessBasePtPrfCap ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).2.1
        1 (fun _ => Comp.query g (.var .zero))
        (fun x =>
          Bmul * J_rs.qCost g +
            (mkCapTagEntry
              (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
                (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt))
              w hw0 (g := g) (sessBasePtPrfCap ℓ g) S0
              (adm_noTbl (J_rs.cod g)
                (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).2.2.2 x) :=
    fun g hno S0 hS0 hbits =>
      PrimOKCHT.mono_time
        (nativeQueryPrimOKNPt_cap_HT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := J_rs) P hw0 (sessBasePtPrfCap ℓ) g
          (fits_mono (sessBasePtPrfCap_le ℓ g) hcap) hPt
          (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hS0 hbits (hdec g) hsplit
          (hPA g))
        (fun _ => Nat.le_add_left _ _)
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)) hU
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_t w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_t w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_t w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_t w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
      (curveOpDomSer_t w regQ_ge13 [false] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
      (curveOpDomSer_t w regQ_ge13 [false] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
  · have ho : spqrOpFlat o = true := hU
    have hG : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
        (.inl ⟨.inr o, h⟩) =
        (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0
          (g := .inl ⟨.inr o, h⟩) (spkOpCap ℓ (.spqr o))
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (adm_noTbl _ (spqrCod_adm o))).1 := by
      dsimp only [reSampQC, sessBasePtPrfQueryCode]; simp only [ho, ↓reduceDIte]
    have hL : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
        (.inl ⟨.inr o, h⟩) =
        (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0
          (g := .inl ⟨.inr o, h⟩) (spkOpCap ℓ (.spqr o))
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (adm_noTbl _ (spqrCod_adm o))).2.1 := by
      dsimp only [reSampQC, sessBasePtPrfQueryCode]; simp only [ho, ↓reduceDIte]
    have hR : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
        (.inl ⟨.inr o, h⟩) = 1 := by
      dsimp only [reSampQC, sessBasePtPrfQueryCode]; simp only [ho, ↓reduceDIte]; rfl
    have hX : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
        (.inl ⟨.inr o, h⟩) =
        (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0
          (g := .inl ⟨.inr o, h⟩) (spkOpCap ℓ (.spqr o))
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (adm_noTbl _ (spqrCod_adm o))).2.2.2 := by
      dsimp only [reSampQC, sessBasePtPrfQueryCode]; simp only [ho, ↓reduceDIte]; rfl
    rw [hG, hL, hR, hX]
    exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
      (spqrFlatOpDomSer_t w regQ_ge13 [false] o ho)
      (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (samplePtDomSer_t w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
  · exact htag (.inr (.inr ())) rfl (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (extractPtPrfChalSer_t w regQ_ge13 [true])
      (extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])

/-- **Full-tag `QueryCodeOKOnHT` for `sessBasePtPrfQueryCode` across `(fun _ => True)`** (given
`NSerIT` on `spqrChainAddEpochDomSer`). -/
theorem sessBasePtPrfQueryCode_okOnHT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (hAddEpoch : NSerIT (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      P w M (_root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let J_rs := reSampI
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
  have hFlat := sessBasePtPrfQueryCode_okOnHT_flat ℓ Pt hLaw hPt C K Dh encPt encT decT lam
    (Bmul := Bmul) hw0 hcap M P hPA
  intro g _
  by_cases hg : sessBaseFlatTagB g = true
  · exact hFlat g hg
  · rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · exact absurd rfl hg
    · exact absurd rfl hg
    · exact absurd rfl hg
    · exact absurd rfl hg
    · exact absurd rfl hg
    · exact absurd rfl hg
    · have ho' : o = .spqrChainAddEpoch := by
        cases o <;> first | rfl | exact absurd rfl hg
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      have hDomLaw := ptPrf_primAdd_domain ℓ Pt hLaw
      have hdec : ∀ x : (J_rs.dom (.inl ⟨.inr .spqrChainAddEpoch, h⟩)).denote,
          BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
            (BitCodec.encode (⟨.inl ⟨.inr .spqrChainAddEpoch, h⟩, x⟩ :
              Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
          some (⟨.inl ⟨.inr .spqrChainAddEpoch, h⟩, x⟩, []) :=
        fun x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨_, x⟩ []
      have hsplit := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
      have hG : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0
            (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩) (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).1 := by
        dsimp only [reSampQC, sessBasePtPrfQueryCode]; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hL : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0
            (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩) (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.1 := by
        dsimp only [reSampQC, sessBasePtPrfQueryCode]; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hR : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 1 := by
        dsimp only [reSampQC, sessBasePtPrfQueryCode]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0
            (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩) (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.2.2 := by
        dsimp only [reSampQC, sessBasePtPrfQueryCode]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact PrimOKCHT.mono_time
        (nativeQueryPrimOKNPt_cap_HT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := J_rs) P hw0 (sessBasePtPrfCap ℓ) (.inl ⟨.inr .spqrChainAddEpoch, h⟩)
          (fits_mono (sessBasePtPrfCap_le ℓ (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) hcap) hPt
          (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) rfl
          (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) hAddEpoch
          (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          hdec hsplit (hPA (.inl ⟨.inr .spqrChainAddEpoch, h⟩)))
        (fun _ => Nat.le_add_left _ _)
    · exact absurd rfl hg
    · exact absurd rfl hg

theorem compilePhase_compOKGHT_of_genOKCHT_sess {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hg : GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time := by
  obtain ⟨hlen, time, htime, hok⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := by
    unfold compilePhase phaseProg
    exact blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len])
  exact ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom hblk⟩

/-- Pull back a wire-level `supportWhere` `< B` touched bound along any `WireIso S₀ W`
(covers both `WireIso.ofBij` and `WireIso.ofSurj`). -/
theorem touched_wireIso_sess {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) {r w B : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {fuel : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    {out : List Bool} {c_end : RAMCfg r}
    (hmem : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w M p fuel snap bs)) :
    ∀ a ∈ c_end.touched, a < B := by
  rw [ramRunPhase_transport e] at hmem
  exact hTch (supportWhere_wireIso_subset e (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
    (fun q a => (shortAnsAt_wireIso_iff e ansW q a).1) _ hmem)

/-- Postcondition monotonicity for `RAMPhaseHaltsStepAt`. -/
theorem ramPhaseHaltsStepAt_mono_post_sess {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (himp : ∀ out snap', post out snap' → post' out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post' snap bs := by
  obtain ⟨c₀, hload, hrun⟩ := h
  exact ⟨c₀, hload, ramRunHaltsAt_mono_post spec himp hrun⟩

/-- Non-emptiness of `ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ)` under `|encode Pt| ≤ 512`. -/
theorem shortAnsNonemptyAt_sessPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) := by
  have hFit := sessPrimImpl_shortAnsAt ℓ Pt hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  intro pq
  obtain ⟨a, ha⟩ := OracleComp.support_nonempty
    (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam pq)
  exact ⟨a, hFit pq a ha⟩

theorem shortAnsNonemptyAt_ptPrf {Pt : Type} [BitCodec Pt] :
    ShortAnsNonemptyAt (PtPrfGA Pt) ptPrfAnsBudget :=
  fun q => ⟨0#256, ptPrf_shortAnsAt_all q 0#256⟩

theorem shortAnsNonemptyAt_sessGA (ℓ : ℕ) {nAns : ℕ} (hnAns : 1 ≤ nAns) :
    ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns) := by
  rintro ((((q | q) | q) | q) | q)
  · refine ⟨none, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    change (false :: false :: false :: false :: (BitCodec.encode q ++ [false])).length ≤
      (false :: false :: false :: false :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    change (false :: false :: false :: true :: (BitCodec.encode q ++ [false])).length ≤
      (false :: false :: false :: true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    change (false :: false :: true :: (BitCodec.encode q ++ [false])).length ≤
      (false :: false :: true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    change (false :: true :: (BitCodec.encode q ++ [false])).length ≤
      (false :: true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    change (true :: (BitCodec.encode q ++ [false])).length ≤
      (true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]; omega

/-- Touched-augmented 1-stage state invariant (`InvN` + `∀ a ∈ snap.touched, a < B`). -/
@[expose] def InvSessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ qFuel B : ℕ) (σ : Ty S₀) (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w enc HB Δ qFuel σ n snap s ∧ ∀ a ∈ snap.touched, a < B

/-- Touched-augmented 2-stage Stage-1 state invariant (`Inv1N` + `∀ a ∈ snap.touched, a < B`). -/
@[expose] def Inv1SessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ q₁ q₂ B : ℕ) (σ : Ty S₀) (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  Inv1N w enc HB Δ q₁ q₂ σ n snap s ∧ ∀ a ∈ snap.touched, a < B

/-- Touched-augmented 2-stage Stage-2 state invariant (`Inv2N` + `∀ a ∈ snap.touched, a < B`). -/
@[expose] def Inv2SessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ q₁ q₂ B : ℕ) (σ : Ty S₀) (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  Inv2N w enc HB Δ q₁ q₂ σ n snap s ∧ ∀ a ∈ snap.touched, a < B

/-- Touched-augmented 2-stage paused state invariant (`InvPN` + `∀ a ∈ snap.touched, a < B`). -/
@[expose] def InvPSessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ q₁ q₂ B : ℕ) (π σ : Ty S₀) (snap : RAMSnapshot numRegs) (pv : π.denote)
    (s : σ.denote) : Prop :=
  InvPN w enc HB Δ q₁ q₂ π σ snap pv s ∧ ∀ a ∈ snap.touched, a < B

/-! ### 3.1 Challenger-Level `< B` Touched Closers & `RAMPhaseHaltsStepAt` for 1-Stage `nativeRC` -/

/-- **Challenger-level `< B` touched bound for `(compileRedB B_mul w E EC R (nativeRC ...)).initProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC_init_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel : ℕ)
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.init))
    (hΔ : cc.tD + (B_mul * R.init.cost + xI) ≤ Δ)
    {x : rIn.denote} {bs : List Bool} {β : Type} {mapOut : (Ty.prod aIn R.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOK I w M enc (nativeRC E EC R cc FB HB dst xI xS xF).init
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (compLen E EC R.init) (B_mul * R.init.cost + xI)
      (RAMSnapshot.empty numRegs) bs (.prod aIn R.σ) (.cons x .nil) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → rIn.denote → Prop} (hx : InD bs x)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD)
    {Pser : aIn.denote → Prop} {Out : List Bool → aIn.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.init (.cons x .nil)), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) 0
      (Hmax HB Δ qFuel) cc.tS aIn Pser (fun _ => True) Out)
    {XI : Env [rIn] → ℕ} (hXI : XI (.cons x .nil) ≤ xI)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
    (hfits : compFitsW w enc Ans R.init (.cons x .nil))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRedB B_mul w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).initP
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      fuel (RAMSnapshot.empty numRegs) bs) at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess (nativeRC E EC R cc FB HB dst xI xS xF).init hgen le_rfl
  have hHm : HB + (qFuel + 2) * Δ = Hmax HB Δ qFuel := rfl
  have hk : Δ ≤ (qFuel + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have htB : time (.cons x .nil) ≤ B_mul * R.init.cost + xI :=
    (htime (.cons x .nil)).trans (Nat.add_le_add_left hXI _)
  exact initPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.init) (Hmax HB Δ qFuel) xI (compLen E EC R.init)
    (B_mul * R.init.cost + xI) hB _ hlB R.init hDS hWH hL (by omega) hin hx hDes hPG hser htB
    hfits hok fuel hdstB hmem'

/-- **Challenger-level `< B` touched bound for `(compileRedB B_mul w E EC R (nativeRC ...)).handleProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC_handle_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel : ℕ)
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.handle))
    (hΔ : cc.tD + (B_mul * R.handle.cost + xS) ≤ Δ)
    {n : ℕ} (hn : n < qFuel) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hinvT : InvSessT w enc HB Δ qFuel B R.σ (n + 1) snap s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (nativeRC E EC R cc FB HB dst xI xS xF).step
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (compLen E EC R.handle) (B_mul * R.handle.cost + xS)
      snap bs R.handle (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Cd.R.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.handle (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) 0
      (Hmax HB Δ qFuel) cc.tS Cd.R Pser Extra Out)
    {XS : Env [R.σ, Cd.Q] → ℕ} (hXS : XS (.cons s (.cons q .nil)) ≤ xS)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
    (hfits : compFitsW w enc Ans R.handle (.cons s (.cons q .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRedB B_mul w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).handleP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      fuel snap bs) at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess (nativeRC E EC R cc FB HB dst xI xS xF).step hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : (qFuel - (n + 1) + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + (qFuel + 2) * Δ = Hmax HB Δ qFuel := rfl
  have htB : time (.cons s (.cons q .nil)) ≤ B_mul * R.handle.cost + xS :=
    (htime (.cons s (.cons q .nil))).trans (Nat.add_le_add_left hXS _)
  exact handlePCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.handle) (Hmax HB Δ qFuel) xS (compLen E EC R.handle)
    (B_mul * R.handle.cost + xS) hB _ hlB R.handle hDS hsnap_tch hWH hL hHp1 (by omega) hin hq
    hDes hExtra_pre hExtra_load hPG hser htB hfits hok fuel hdstB hmem'

/-- **Challenger-level `< B` touched bound for `(compileRedB B_mul w E EC R (nativeRC ...)).finishProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC_finish_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel : ℕ)
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.finish))
    (hΔ : cc.tD + (B_mul * R.finish.cost + xF) ≤ Δ)
    {n : ℕ} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote} {b : aOut.denote}
    (hinvT : InvSessT w enc HB Δ qFuel B R.σ n snap s)
    {bs : List Bool} {β : Type} {mapOut : out.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (nativeRC E EC R cc FB HB dst xI xS xF).fin
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (compLen E EC R.finish) (B_mul * R.finish.cost + xF)
      snap bs R.finish (.cons s (.cons b .nil)) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → aOut.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD)
    {Pser : out.denote → Prop} {Out : List Bool → out.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.finish (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) 0
      (Hmax HB Δ qFuel) cc.tS out Pser (fun _ => True) Out)
    {XF : Env [R.σ, aOut] → ℕ} (hXF : XF (.cons s (.cons b .nil)) ≤ xF)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
    (hfits : compFitsW w enc Ans R.finish (.cons s (.cons b .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRedB B_mul w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).finishP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      fuel snap bs) at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess (nativeRC E EC R cc FB HB dst xI xS xF).fin hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : (qFuel - n + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + (qFuel + 2) * Δ = Hmax HB Δ qFuel := rfl
  have htB : time (.cons s (.cons b .nil)) ≤ B_mul * R.finish.cost + xF :=
    (htime (.cons s (.cons b .nil))).trans (Nat.add_le_add_left hXF _)
  exact finishPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.finish) (Hmax HB Δ qFuel) xF (compLen E EC R.finish)
    (B_mul * R.finish.cost + xF) hB _ hlB R.finish hDS hsnap_tch hWH hL hHp1 (by omega) hin hb_in
    hDes hPG hser htB hfits hok fuel hdstB hmem'

theorem nativeRC2_init_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
    (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + ccI.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ (q₁ + q₂ + 1) + ccI.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.init))
    (hΔ : ccI.tD + (B_mul * R₂.init.cost + xI) ≤ Δ)
    {x : rIn.denote} {bs : List Bool} {β : Type} {mapOut : (Ty.prod aIn R₂.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOK I w M enc
      (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R₂.init)
      (compLen E EC R₂.init) (B_mul * R₂.init.cost + xI)
      (RAMSnapshot.empty numRegs) bs (.prod aIn R₂.σ) (.cons x .nil) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → rIn.denote → Prop} (hx : InD bs x)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R₂.init)
      1 (ccI.desLen rIn) HB ccI.tD rIn InD)
    {Pser : aIn.denote → Prop} {Out : List Bool → aIn.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.init (.cons x .nil)), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R₂.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R₂.init + 7 + 2) (ccI.serLen aIn) 0
      (Hmax HB Δ (q₁ + q₂ + 1)) ccI.tS aIn Pser (fun _ => True) Out)
    {XI : Env [rIn] → ℕ} (hXI : XI (.cons x .nil) ≤ xI)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.init) (compLen E EC R₂.init) (compReq E EC R₂.init) XI R₂.init)
    (hfits : compFitsW w enc Ans R₂.init (.cons x .nil))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRed2B B_mul w E EC R₂
            (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).initP
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  let rc2 := nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC rc2.init R₂.init)
      fuel (RAMSnapshot.empty numRegs) bs) at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess rc2.init hgen le_rfl
  have hHm : HB + ((q₁ + q₂ + 1) + 2) * Δ = Hmax HB Δ (q₁ + q₂ + 1) := rfl
  have hk : Δ ≤ ((q₁ + q₂ + 1) + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have htB : time (.cons x .nil) ≤ B_mul * R₂.init.cost + xI :=
    (htime (.cons x .nil)).trans (Nat.add_le_add_left hXI _)
  exact initPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccI FB HB dst
    (compReq E EC R₂.init) (Hmax HB Δ (q₁ + q₂ + 1)) xI (compLen E EC R₂.init)
    (B_mul * R₂.init.cost + xI) hB _ hlB R₂.init hDS hWH hL (by omega) hin hx hDes hPG hser htB
    hfits hok fuel hdstB hmem'

/-- **Challenger-level `< B` touched bound for `(compileRed2B B_mul w E EC R₂ (nativeRC2 ...)).handlePreProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC2_pre_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
    (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + ccP.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ (q₁ + q₂ + 1) + ccP.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.handlePre))
    (hΔ : ccP.tD + (B_mul * R₂.handlePre.cost + xP) + 2 ≤ Δ)
    {n : ℕ} (hn : n < q₁) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R₂.σ.denote}
    (hinvT : Inv1SessT w enc HB Δ q₁ q₂ B R₂.σ (n + 1) snap s)
    {bs : List Bool} {β : Type}
    {mapOut : (Ty.sum (.prod Cd.R R₂.σ) (.prod ch (.prod R₂.π R₂.σ))).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans
      (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R₂.handlePre)
      (compLen E EC R₂.handlePre) (B_mul * R₂.handlePre.cost + xP)
      snap bs R₂.handlePre (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R₂.handlePre)
      0 (ccP.desLen Cd.Q) HB ccP.tD Cd.Q InD)
    {Pser : (Ty.sum Cd.R ch).denote → Prop} {Out : List Bool → (Ty.sum Cd.R ch).denote → Prop}
    (hPGL : ∀ r s',
      .inl (r, s') ∈ gsupp I Ans (wireEval R₂.handlePre (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s',
      .inr (c, pv, s') ∈ gsupp I Ans (wireEval R₂.handlePre (.cons s (.cons q .nil))) →
        Pser (.inr c))
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R₂.handlePre)
      (ccP.desLen Cd.Q + 5 + compLen E EC R₂.handlePre + 15 + 2)
      (ccP.serLen (.sum Cd.R ch)) 0 (Hmax HB Δ (q₁ + q₂ + 1)) ccP.tS (.sum Cd.R ch) Pser
      (fun _ => True) Out)
    {XP : Env [R₂.σ, Cd.Q] → ℕ} (hXP : XP (.cons s (.cons q .nil)) ≤ xP)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.handlePre) (compLen E EC R₂.handlePre) (compReq E EC R₂.handlePre)
      XP R₂.handlePre)
    (hfits : compFitsW w enc Ans R₂.handlePre (.cons s (.cons q .nil)))
    (fuel : ℕ) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRed2B B_mul w E EC R₂
            (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).handlePreP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  let rc2 := nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC rc2.pre R₂.handlePre) fuel snap bs)
    at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess rc2.pre hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : ((q₁ + q₂ + 1) - (n + 1 + q₂ + 1) + 1) * Δ + Δ ≤ ((q₁ + q₂ + 1) + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + ((q₁ + q₂ + 1) + 2) * Δ = Hmax HB Δ (q₁ + q₂ + 1) := rfl
  have htB : time (.cons s (.cons q .nil)) ≤ B_mul * R₂.handlePre.cost + xP :=
    (htime (.cons s (.cons q .nil))).trans (Nat.add_le_add_left hXP _)
  exact prePCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccP FB HB dst
    (compReq E EC R₂.handlePre) (Hmax HB Δ (q₁ + q₂ + 1)) xP (compLen E EC R₂.handlePre)
    (B_mul * R₂.handlePre.cost + xP) hB _ hlB R₂.handlePre hDS hsnap_tch hWH hL hHp1 (by omega)
    hin hq hDes hPGL hPGR hser htB hfits hok fuel hmem'

/-- **Challenger-level `< B` touched bound for `(compileRed2B B_mul w E EC R₂ (nativeRC2 ...)).chDoneProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC2_cd_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
    (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + ccC.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ (q₁ + q₂ + 1) + ccC.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.chDone))
    (hΔ : ccC.tD + (B_mul * R₂.chDone.cost + xC) ≤ Δ)
    {n : ℕ} (hn : n ≤ q₁) {snap : RAMSnapshot numRegs} {s : R₂.σ.denote} {b : aOut.denote}
    (hinvT : Inv1SessT w enc HB Δ q₁ q₂ B R₂.σ n snap s)
    {bs : List Bool} {β : Type} {mapOut : ch.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans
      (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R₂.chDone)
      (compLen E EC R₂.chDone) (B_mul * R₂.chDone.cost + xC)
      snap bs R₂.chDone (.cons s (.cons b .nil)) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → aOut.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R₂.chDone)
      0 (ccC.desLen aOut) HB ccC.tD aOut InD)
    {Pser : ch.denote → Prop} {Out : List Bool → ch.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.chDone (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R₂.chDone)
      (ccC.desLen aOut + 5 + compLen E EC R₂.chDone + 4 + 2)
      (ccC.serLen ch) 0 (Hmax HB Δ (q₁ + q₂ + 1)) ccC.tS ch Pser (fun _ => True) Out)
    {XC : Env [R₂.σ, aOut] → ℕ} (hXC : XC (.cons s (.cons b .nil)) ≤ xC)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.chDone) (compLen E EC R₂.chDone) (compReq E EC R₂.chDone)
      XC R₂.chDone)
    (hfits : compFitsW w enc Ans R₂.chDone (.cons s (.cons b .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRed2B B_mul w E EC R₂
            (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).chDoneP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  let rc2 := nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC rc2.cd R₂.chDone) fuel snap bs)
    at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess rc2.cd hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : ((q₁ + q₂ + 1) - (n + q₂ + 1) + 1) * Δ + Δ ≤ ((q₁ + q₂ + 1) + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + ((q₁ + q₂ + 1) + 2) * Δ = Hmax HB Δ (q₁ + q₂ + 1) := rfl
  have htB : time (.cons s (.cons b .nil)) ≤ B_mul * R₂.chDone.cost + xC :=
    (htime (.cons s (.cons b .nil))).trans (Nat.add_le_add_left hXC _)
  exact cdPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccC FB HB dst
    (compReq E EC R₂.chDone) (Hmax HB Δ (q₁ + q₂ + 1)) xC (compLen E EC R₂.chDone)
    (B_mul * R₂.chDone.cost + xC) hB _ hlB R₂.chDone hDS hsnap_tch hWH hL hHp1 (by omega) hin
    hb_in hDes hPG hser htB hfits hok fuel hdstB hmem'

/-- **Challenger-level `< B` touched bound for `(compileRed2B B_mul w E EC R₂ (nativeRC2 ...)).resumeProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC2_res_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
    (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + ccR.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ (q₁ + q₂ + 1) + ccR.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.resume))
    (hdst : 2 < dst)
    (hΔ : ccR.tD + (B_mul * R₂.resume.cost + xR) ≤ Δ)
    {snap : RAMSnapshot numRegs} {pv : R₂.π.denote} {s : R₂.σ.denote} {y : rIn2.denote}
    (hinvT : InvPSessT w enc HB Δ q₁ q₂ B R₂.π R₂.σ snap pv s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R₂.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans
      (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R₂.resume)
      (compLen E EC R₂.resume) (B_mul * R₂.resume.cost + xR)
      snap bs R₂.resume (.cons s (.cons pv (.cons y .nil))) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → rIn2.denote → Prop} (hy : InD bs y)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R₂.resume)
      0 (ccR.desLen rIn2) HB ccR.tD rIn2 InD)
    {Pser : Cd.R.denote → Prop} {Out : List Bool → Cd.R.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.resume (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R₂.resume)
      (ccR.desLen rIn2 + 11 + compLen E EC R₂.resume + 7 + 2)
      (ccR.serLen Cd.R) 0 (Hmax HB Δ (q₁ + q₂ + 1)) ccR.tS Cd.R Pser (fun _ => True) Out)
    {XR : Env [R₂.σ, R₂.π, rIn2] → ℕ} (hXR : XR (.cons s (.cons pv (.cons y .nil))) ≤ xR)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.resume) (compLen E EC R₂.resume) (compReq E EC R₂.resume)
      XR R₂.resume)
    (hfits : compFitsW w enc Ans R₂.resume (.cons s (.cons pv (.cons y .nil))))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRed2B B_mul w E EC R₂
            (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).resumeP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  let rc2 := nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC rc2.res R₂.resume) fuel snap bs)
    at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess rc2.res hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _, _, hSt2, _, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : ((q₁ + q₂ + 1) - (q₂ + 1) + 1) * Δ + Δ ≤ ((q₁ + q₂ + 1) + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + ((q₁ + q₂ + 1) + 2) * Δ = Hmax HB Δ (q₁ + q₂ + 1) := rfl
  have htB : time (.cons s (.cons pv (.cons y .nil))) ≤ B_mul * R₂.resume.cost + xR :=
    (htime (.cons s (.cons pv (.cons y .nil)))).trans (Nat.add_le_add_left hXR _)
  exact resPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccR FB HB dst
    (compReq E EC R₂.resume) (Hmax HB Δ (q₁ + q₂ + 1)) xR (compLen E EC R₂.resume)
    (B_mul * R₂.resume.cost + xR) hB _ hlB R₂.resume hDS hsnap_tch hWH hL hdst hHp1 (by omega)
    (by omega) hin hy hDes hPG hser htB hfits hok fuel hdstB hmem'

/-- **Challenger-level `< B` touched bound for `(compileRed2B B_mul w E EC R₂ (nativeRC2 ...)).handlePostProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC2_post_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
    (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + ccO.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ (q₁ + q₂ + 1) + ccO.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.handlePost))
    (hΔ : ccO.tD + (B_mul * R₂.handlePost.cost + xO) ≤ Δ)
    {n : ℕ} (hn : n < q₂) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R₂.σ.denote}
    (hinvT : Inv2SessT w enc HB Δ q₁ q₂ B R₂.σ (n + 1) snap s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R₂.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans
      (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R₂.handlePost)
      (compLen E EC R₂.handlePost) (B_mul * R₂.handlePost.cost + xO)
      snap bs R₂.handlePost (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R₂.handlePost)
      0 (ccO.desLen Cd.Q) HB ccO.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Cd.R.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.handlePost (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R₂.handlePost)
      (ccO.desLen Cd.Q + 5 + compLen E EC R₂.handlePost + 7 + 2)
      (ccO.serLen Cd.R) 0 (Hmax HB Δ (q₁ + q₂ + 1)) ccO.tS Cd.R Pser Extra Out)
    {XO : Env [R₂.σ, Cd.Q] → ℕ} (hXO : XO (.cons s (.cons q .nil)) ≤ xO)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.handlePost) (compLen E EC R₂.handlePost) (compReq E EC R₂.handlePost)
      XO R₂.handlePost)
    (hfits : compFitsW w enc Ans R₂.handlePost (.cons s (.cons q .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRed2B B_mul w E EC R₂
            (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).handlePostP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  let rc2 := nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC rc2.post R₂.handlePost) fuel snap bs)
    at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess rc2.post hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : ((q₁ + q₂ + 1) - (n + 1) + 1) * Δ + Δ ≤ ((q₁ + q₂ + 1) + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + ((q₁ + q₂ + 1) + 2) * Δ = Hmax HB Δ (q₁ + q₂ + 1) := rfl
  have htB : time (.cons s (.cons q .nil)) ≤ B_mul * R₂.handlePost.cost + xO :=
    (htime (.cons s (.cons q .nil))).trans (Nat.add_le_add_left hXO _)
  exact handlePCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccO FB HB dst
    (compReq E EC R₂.handlePost) (Hmax HB Δ (q₁ + q₂ + 1)) xO (compLen E EC R₂.handlePost)
    (B_mul * R₂.handlePost.cost + xO) hB _ hlB R₂.handlePost hDS hsnap_tch hWH hL hHp1 (by omega)
    hin hq hDes hExtra_pre hExtra_load hPG hser htB hfits hok fuel hdstB hmem'

/-- **Challenger-level `< B` touched bound for `(compileRed2B B_mul w E EC R₂ (nativeRC2 ...)).finishProg`**
over any `e : WireIso (wireSpec I) W_chal` at arbitrary `fuel : ℕ`. -/
theorem nativeRC2_fin_touched_lt {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
    (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + ccF.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ (q₁ + q₂ + 1) + ccF.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.finish))
    (hdst : 2 < dst)
    (hΔ : ccF.tD + (B_mul * R₂.finish.cost + xF) ≤ Δ)
    {n : ℕ} (hn : n ≤ q₂) {snap : RAMSnapshot numRegs} {s : R₂.σ.denote}
    {b : aOut.denote} {y : rIn2.denote}
    (hinvT : Inv2SessT w enc HB Δ q₁ q₂ B R₂.σ n snap s)
    {bs : List Bool} {β : Type} {mapOut : out.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans
      (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R₂.finish)
      (compLen E EC R₂.finish) (B_mul * R₂.finish.cost + xF)
      snap bs R₂.finish (.cons s (.cons b (.cons y .nil))) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → (Ty.prod aOut rIn2).denote → Prop} (hby : InD bs (b, y))
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R₂.finish)
      0 (ccF.desLen (.prod aOut rIn2)) HB ccF.tD (.prod aOut rIn2) InD)
    {Pser : out.denote → Prop} {Out : List Bool → out.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.finish (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R₂.finish)
      (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R₂.finish + 3 + 2)
      (ccF.serLen out) 0 (Hmax HB Δ (q₁ + q₂ + 1)) ccF.tS out Pser (fun _ => True) Out)
    {XF : Env [R₂.σ, aOut, rIn2] → ℕ} (hXF : XF (.cons s (.cons b (.cons y .nil))) ≤ xF)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.finish) (compLen E EC R₂.finish) (compReq E EC R₂.finish)
      XF R₂.finish)
    (hfits : compFitsW w enc Ans R₂.finish (.cons s (.cons b (.cons y .nil))))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRed2B B_mul w E EC R₂
            (nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF)).finishP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  let rc2 := nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC rc2.fin R₂.finish) fuel snap bs)
    at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess rc2.fin hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : ((q₁ + q₂ + 1) - n + 1) * Δ + Δ ≤ ((q₁ + q₂ + 1) + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + ((q₁ + q₂ + 1) + 2) * Δ = Hmax HB Δ (q₁ + q₂ + 1) := rfl
  have htB : time (.cons s (.cons b (.cons y .nil))) ≤ B_mul * R₂.finish.cost + xF :=
    (htime (.cons s (.cons b (.cons y .nil)))).trans (Nat.add_le_add_left hXF _)
  exact fin2PCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccF FB HB dst
    (compReq E EC R₂.finish) (Hmax HB Δ (q₁ + q₂ + 1)) xF (compLen E EC R₂.finish)
    (B_mul * R₂.finish.cost + xF) hB _ hlB R₂.finish hDS hsnap_tch hWH hL hdst hHp1 (by omega) hin
    hby hDes hPG hser htB hfits hok fuel hdstB hmem'

@[expose] def sessionBankSize (w : ℕ) : ℕ := 2 ^ (w - 4)

/-- **Unconditional `> 4×` headroom below `sessionBankSize w = 2 ^ (w - 4)`** from
`64 ≤ w` and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`:
`4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) < 2 ^ (w - 4)`. -/
theorem sessionRAMTimeMax_four_mul_lt_bankSize {ℓ w n qep q : ℕ}
    (hw64 : 64 ≤ w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) < sessionBankSize w := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hp : (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) < 2 ^ w :=
    Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  have h1024 : 1024 ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
    omega
  have hw65 : 65 ≤ w + 1 := by omega
  have hM : 65 * (2 * sessionRAMTimeMax ℓ qep q n + n + 1) ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    rw [Nat.mul_comm 65]
    exact Nat.mul_le_mul_left _ hw65
  have hpow : 2 ^ w = 16 * sessionBankSize w := by
    unfold sessionBankSize
    rw [show w = (w - 4) + 4 by omega, Nat.pow_add]
    change 2 ^ (w - 4) * 16 = 16 * 2 ^ (w - 4)
    exact Nat.mul_comm _ _
  omega

end SessionDesSampQueries

/-! ## §5. Machine-Checked Regime A (`w = 64, q ≤ 138`) & Regime B (`w = 192, n = 2 ^ 130`) `> 4×` Slack Witnesses -/

section SatisfiabilityWitnesses

private theorem log2_139 : Nat.log 2 139 = 7 :=
  (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).2 ⟨by decide, by decide⟩

private theorem log2_138 : Nat.log 2 138 = 7 :=
  (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).2 ⟨by decide, by decide⟩

theorem sessionTouched_witness_regimeA_w64 :
    let w := 64
    let ℓ := 1024
    let qep := 138
    let q := 138
    let n := 2 ^ 20
    let B := Hmax (spkSessHB n) (spkSessDelta ℓ q n) q + spkSessTS ℓ
    let S_sess := 2 * sessionRAMTimeMax ℓ qep q n + n + 2
    RAMWordWindow w ∧
    q = 138 ∧
    2 * (q + 1) + 25002 < 2 ^ 32 ∧
    sessionWireMin ≤ n ∧
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n ∧
    LayoutOK spkSessFB (spkSessHB n) spkSessDst 1024 ∧
    NatWidthOK w (spkSessHB n) (spkSessDelta ℓ q n) q (spkSessTS ℓ) ∧
    4 * B < S_sess ∧
    4 * S_sess < sessionBankSize w ∧
    16 * B < sessionBankSize w := by
  have hMax_eq : sessionRAMTimeMax 1024 138 138 (2 ^ 20) =
      ramTime
        (2 ^ 12 * 141 ^ 2 * (25000 + (7 + 1)) +
          (2 ^ 24 * 141 + 2 ^ 10 * 141 ^ 2 + 2 ^ 12 * 141 * (7 + 1)) +
          min (2 ^ 12 * 141 ^ 2 * (25000 + (7 + 1)))
            (2 ^ 14 * 141 ^ 2 + 2 ^ 15 * 141 * (25000 + (7 + 1))) +
          min (2 ^ 10 * 139 ^ 2 + 2 ^ 9 * 25000 * 139 + 2 ^ 8 * 139 * (7 + 1))
            (139 * (64 * (1024 + 512) + 64 * (7 + 1) + 64 * (7 + 1) + 2 ^ 9 * 25000)) +
          16 * 140)
        140 (2 ^ 20) := by
    unfold sessionRAMTimeMax fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
      spkHopBudgetN spkLeakRedUBudgetN maxForwardJumps
    rw [show 138 + 2 + 1 = 141 from rfl, show 138 + 1 = 139 from rfl,
      show 138 + 2 = 140 from rfl, log2_139, log2_138]
  have hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 1024 138 138 (2 ^ 20)) (2 ^ 20) := by
    unfold RAMWidthOK
    rw [hMax_eq]
    unfold ramTime ramTimeK ramQueryIOK ramTime0
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by decide) (by decide))
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize (by decide : 64 ≤ 64) hW
  dsimp only
  refine ⟨⟨by decide, by decide⟩, rfl, by decide, ?_, hW, ⟨by decide, ?_, ?_⟩,
    ⟨by decide, ?_⟩, ?_, hBank, ?_⟩
  · unfold sessionWireMin; decide
  · unfold spkSessHB; decide
  · unfold spkSessFB spkSessDst spkSessHB; decide
  · unfold Fits Hmax spkSessHB spkSessDelta spkSessTS
      Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessRespCap; decide
  · rw [hMax_eq]
    unfold ramTime ramTimeK ramQueryIOK ramTime0 Hmax spkSessHB spkSessDelta spkSessTS
      Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessRespCap
    decide
  · unfold sessionBankSize Hmax spkSessHB spkSessDelta spkSessTS
      Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessRespCap
    decide

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Session.SessionTouchedClose
