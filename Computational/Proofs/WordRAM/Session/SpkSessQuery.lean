/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AtomicT1  -- proof-setup: allow-public-import DynKit and HioD appear in exported simulation reduction wrappers
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import sessAllOpDomSer and QueryCode combinators appear in exported QueryCode definitions
public import Computational.Proofs.WordRAM.Session.SpkSessCodec  -- proof-setup: allow-public-import sessGameCodecCode, smRBits, and SpkExtCode/SpkCompile types appear in exported parameter constructors
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import exprCalls_of_exprOps appears in @[expose] DynKit definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Tag `QueryCode`s, Sharp `smQT` Deserialization, `wOpSamp` Bridges, and `SimHoles` Reducers (`Session/SpkSessQuery`)

**Not trusted.** Provides the shared Word-RAM query/codec/fuel assembly for the five `SessG ℓ`
reductions (`epoch0Red`, `uniformStartRed`, `spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`):

1. **Sharp `smQDesCode_desOK_sharp` & `nativeRC_reSampR_eq` (§1)**:
   * Bounds `Des.ndes` allocation + step count on `smQLOfQ q` branch-by-branch (`184 * |bs|` on
     `Deliver`/`Inject` rather than the `1460 * |bs|` sum of all 5 branches), keeping `tD`'s `n`
     slope at `256 * n < 1024 * n`.
   * Proves `nativeRC_reSampR_eq`: `reSampEC` + `reSampR` leaves `nativeRC` syntactically unchanged.
2. **Sharp answer-cap `nativeQueryPrimOKNPt_cap` & all-tag `QueryCode`s (§2–§3)**:
   * Evaluates `ndesTD` on the per-tag answer cap `capf g` (`0 * n`) rather than `|encode q| + cap`,
     keeping every oracle call's `n`-slope at `≤ 97 * |encode q|`.
   * Defines `spkOpCap ℓ` (`2048` on fixed-width `≤ 672`-bit codomain ops including `.chainStep`
     and `.deriveMsgKeys`, `32 * ℓ + 2 ^ 20` / `64 * ℓ + 2 ^ 26` / `2 ^ 18` / `2 ^ 21` / `2 ^ 24` on
     variable-length `Bytes` / `SpqrChainV` / `Plain ℓ` ops) and constructs `sessBasePtPrfQueryCode`
     and `sessCoinBaseQueryCode` with closed `QueryCodeOKOn ... (fun _ => True)`, `GsuppFiniteAll`,
     `compReq ≤ 224 * R.size`, `RedGenOK1 35`, `DynKit`, and unconditional `himpl` at
     `Q := fun _ _ => True`.
3. **`wOpSamp` query-bound `runAdv` / `runCoin` bridges (§4)**:
   * `compileSessBaseAdv_runAdv_wOpSamp` and `compileSessCoinBase_runCoin_wOpSamp` replace
     `R.totalCost qF ≤ c` on `advCls 1` / `coinCls 0` with the direct primitive-query bound
     `(liftRed ... R).totalQueries wOpSamp (fun _ => 0) qF ≤ c`.
4. **Concrete `mkSpkSessBaseParams` / `mkSpkSessCoinParams` & `SimHoles` reducers (§5)**:
   * Reduces `SessBaseAdvSimHoles` and `SessCoinBaseSimHoles` on any `SessG ℓ` reduction `R` to
     `RedOps sessUnliftedOpB R`, `R.size ≤ 2 ^ 25`, phase costs, `compFitsW`,
     `smRBits ≤ spkSessRespCap ℓ`, `reachInit/Step`, and `HioD` (`dynX ≤ xI / xS / xF`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes SessAdv)
open CryptoVerification.E2E.Abstract (sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs advCls advWire coinCls coinWire gameOf
  runAdv runCoin sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow WireCodec packBits ramLiftCoins
  wordBits wordsFor writeWords)
open MainSecurity.RAMBound (nativeWire unifBridge)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicSpqrKemOp AtomicSymOp AtomicUnifBase B BV256
  BV512 Comp CostedReduction Env Expr GameCodec GhostStT Iface Ops PK PlainT PtT Sig Ty
  UniformSamplerTag atomicPureOps atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface isGameQuery liftRen smRT top2Ren)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_prod
  lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl PostLe SampQTbl TEmbed WireBij guardQ
  liftC liftC_cost_le liftE liftRed postC_get simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQuerySess (grpIn grpOutInv sessTbl sessTblL spqrIn
  spqrOutInv symIn symOutInv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_len_le encode_plain_len encode_prod_len encode_publicKey_len
  sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ RedGenOK1
  RedHolesRB compQFit compileRedB compileRedB_eval_eqR_stateful_q)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (one_le_bits)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR SampR asmExtCodeC asmExtRC
  concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ValFitsW gsupp numRegs
  regFp regHp wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono regC regSt
  regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_update execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time TailPost TailPre envHead
  envHead_cons framePre_head guardRun_queryThen mem_gsupp_query qSeg1 qSeg1_exec qSeg1_length
  qSeg1_safe qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  qSeg3N_exec qSeg3N_safe queryTailN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC cost_reSampC reSampC
  reSampI reSampR totalCost_reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_R atomicSampCodeR_ok35' atomicSampR_deq)
open Computational.Proofs.WordRAM.DslBitCodecProofs (Ty.lawful_bitCodec atomicSig_lawful)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim run_simulateQ_cntSim_query_bind
  simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesComb (ndesSum ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost)
open Computational.Proofs.WordRAM.Native.DesFOKN (ndes_desFOKN nwCode_length)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  sessCodIn sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr singleOracleSigma_encode_split
  spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf
  ptBitsOf_spec sLayPt sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits
  sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits flatTimeConst grpOpDomSer grpOpDomSer_bits
  layNoNatTag lawful_wireBij_domCodec ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits
  regQ_ge13 sEnc_eq_aEnc samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits
  spqrOpFlat symOpDomSer symOpDomSer_bits tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (compileExpr_sessPureExtCode_ok
  primAddAnsBits reSampQC reSamp_liftSessBaseRed_redOps sessPureExtCode_extR
  sessPureExtCode_opTableOKSize sessPureOpB sessPureOpSz sessUnliftedOpB sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos wOpSamp)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (ansOK_sessCoinPt_simCoin
 ansOK_sessPt_simAdv coinEmb compileRedB_reSampR dropSamplePtC dropSamplePtC_cost isSamplePt
 liftRed_totalQueries_wBaseQ_eq liftSessBaseRed liftSessBaseRed_eval liftSessBaseRed_totalQueries
 liftSessCoinBaseRed liftSessCoinBaseRed_eval liftSessCoinBaseRed_totalQueries noSamp
 noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC primEmbR ptStbl ptStblC reSampEC
 sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface
 sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinBaseWireBij sessCoinPtIface sessPtIface
 sessTblC wBaseQ withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq advCoin)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseAdvSimHoles SessBaseRedParams
  SessCoinBaseRedParams SessCoinBaseSimHoles coin_prim_domain compileSessBaseAdv
  compileSessCoinBase extractPtPrfBaseWireBij extractPtPrfBase_fwdU postLe_sessTblC
  ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  desFOK_of_constZero_desFOKN finishPCN gen_of_exprGen_asmOn handlePCN initPCN keep_regSt nativeRC
  preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq
  sessInlineExtCode_extOKOn_false sessPureExtCode sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode_desOK_of_fits
  flatPtCodecCode_serNatOKP nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assoc5Code_length assoc5Val
  assoc5Val_smQLOfQ inOK_of_len_le sessClass_allGameQueries sessClass_queryBound
  sessGameCodecCode smQ0 smQ1 smQ23 smQDesCode smQDesLen smQL smQLOfQ smQL_layEnc smQL_noTbl
  smRBits smRMaxFlatConst smRSerCode_serNatOKP smR_decR)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij ofBij_bridge)

namespace Computational.Proofs.WordRAM.Session.SpkSessQuery

/-! ## 1. Sharp `smQDesCode_desOK_sharp` (`186 * |bs|`) and `nativeRC_reSampR_eq` -/

section SharpSmQDes

private theorem desFOK_assocSum_sharp {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len o' len' hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (ho' : o + len = o') (hlen' : len + 26 = len')
    (hD : Computational.Proofs.WordRAM.Compile.Codec.DesFOK (spec := spec) w M enc p o len hb
      regC regT regX (· = regSt) (.sum (.sum A B) C) tD In)
    (hc : BlockAt p o' (Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumCode o'))
    (hIn : ∀ bs v', In' bs v' →
      ∃ v, In bs v ∧ Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal v = v') :
    Computational.Proofs.WordRAM.Compile.Codec.DesFOK (spec := spec) w M enc p o len' hb
      regC regT regX (· = regSt) (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  subst ho'; subst hlen'
  exact Computational.Proofs.WordRAM.Session.SpkSessCodec.desFOK_assocSum hw hD hc hIn

private theorem assoc5Val_eq_sharp {α0 α1 α2 α3 α4 : Type}
    (x : ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4)) :
    Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal
      (Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal
        (Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal x)) = assoc5Val x := by
  rcases x with (((q0 | q1) | q2) | q3) | q4 <;> rfl

/-- Value-sensitive `DesFOKN` for `sLayPtDesCode` keeping `regSt`, bounding `alloc + time` on the
actual value `v` rather than worst-case `layK` across unexecuted `.sum` arms. -/
theorem sLayPt_desFOKN_sharp_keepSt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      Fits w bs.length ∧
      (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t (adm_noTbl t ha))
          (sLayPt_layW w t (adm_noTbl t ha))).alloc v +
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t (adm_noTbl t ha))
          (sLayPt_layW w t (adm_noTbl t ha))).time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regSt) t tD In :=
  ndes_desFOKN (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (· = regSt) tD In nwRegs_regC_regQ regX_ne_regHp keep_regSt
    (fun bs v h => by
      obtain ⟨hbs, hfit, ht⟩ := hIn bs v h
      exact ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
        valFitsW_of_layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) hno v (hbs ▸ hfit), ht⟩)
    hc

private theorem smQL_layK_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    layK (sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)) = 1460 := by
  simp [smQL, SpkSessCodec.sumL5, smQ0, smQ1, smQ23, sLayPt, aFramePt,
    Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, layK]

private theorem smQ23_layK_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    layK (sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩) = 184 := by
  simp [smQ23, sLayPt, aFramePt, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, layK]

private theorem smQL_inr_cost_le (ℓ : ℕ) : 1460 * (2 + 1) ≤ 184 * 2 + 24000 * ℓ + 800000 := by
  linarith

private theorem smQL_alloc_time_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (q : (SessG ℓ).Domain) :
    let L := sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
    let hL := sLayPt_layW w (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
    let v := smQLOfQ (Pt := Pt) q
    (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v ≤
      184 * (BitCodec.encode q).length + 24000 * ℓ + 800000 := by
  intro L hL v
  have henc : (layEnc (aEnc ℓ Pt) L v).length = (BitCodec.encode q).length := by
    rw [smQL_layEnc]
  rcases q with ((((⟨par, m, optR⟩ | ⟨par, m0, m1, optR⟩) | ⟨par, ct⟩) | ⟨par, ct⟩) | par)
  · have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
    rw [smQL_layK_eq, henc] at hcost
    have hlen : (BitCodec.encode (.inl (.inl (.inl (.inl (par, m, optR)))) :
        (SessG ℓ).Domain)).length ≤ 8 * ℓ + 520 := by
      have hm : (BitCodec.encode m).length = 8 * ℓ := vector_bv8_length (n := ℓ) m
      cases par <;> cases optR
      · change (false :: false :: false :: false :: false :: (BitCodec.encode m ++ [false])).length ≤ _
        simp [hm]
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: false :: false ::
          (BitCodec.encode m ++ (true :: BitCodec.encode bv))).length ≤ _
        simp [hm, hbv]
      · change (false :: false :: false :: false :: true :: (BitCodec.encode m ++ [false])).length ≤ _
        simp [hm]
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: false :: true ::
          (BitCodec.encode m ++ (true :: BitCodec.encode bv))).length ≤ _
        simp [hm, hbv]
    omega
  · have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
    rw [smQL_layK_eq, henc] at hcost
    have hlen : (BitCodec.encode (.inl (.inl (.inl (.inr (par, m0, m1, optR)))) :
        (SessG ℓ).Domain)).length ≤ 16 * ℓ + 520 := by
      have hm0 : (BitCodec.encode m0).length = 8 * ℓ := vector_bv8_length (n := ℓ) m0
      have hm1 : (BitCodec.encode m1).length = 8 * ℓ := vector_bv8_length (n := ℓ) m1
      cases par <;> cases optR
      · change (false :: false :: false :: true :: false ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ [false]))).length ≤ _
        simp [hm0, hm1]; omega
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: true :: false ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ (true :: BitCodec.encode bv)))).length ≤ _
        simp [hm0, hm1, hbv]; omega
      · change (false :: false :: false :: true :: true ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ [false]))).length ≤ _
        simp [hm0, hm1]; omega
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: true :: true ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ (true :: BitCodec.encode bv)))).length ≤ _
        simp [hm0, hm1, hbv]; omega
    omega
  · let L23 := sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let hL23 := sLayPt_layW w (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let q23 : (smQ23 ℓ Pt).denote := (ReductionDsl.partyToBool par, ct)
    have hstep : (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v =
        3 * 38 + ((ndes w (aEnc ℓ Pt) hw L23 hL23).alloc q23 +
          (ndes w (aEnc ℓ Pt) hw L23 hL23).time q23) := by
      dsimp only [L, L23, v, q23, smQLOfQ, smQL, SpkSessCodec.sumL5, sLayPt,
        ndes, ndesSum, ndesSumAlloc, ndesSumTime]
      omega
    have hc23 := ndes_cost (enc := aEnc ℓ Pt) hw L23 hL23 q23
    rw [smQ23_layK_eq] at hc23
    have hle23 : (layEnc (aEnc ℓ Pt) L23 q23).length + 3 =
        (BitCodec.encode (.inl (.inl (.inr (par, ct))) : (SessG ℓ).Domain)).length := by
      rw [sLayPt_layEnc (smQ23 ℓ Pt) ⟨trivial, trivial⟩ q23]
      cases par
      · change (false :: BitCodec.encode ct).length + 3 =
          (false :: false :: true :: false :: BitCodec.encode ct).length
        simp only [List.length_cons]
      · change (true :: BitCodec.encode ct).length + 3 =
          (false :: false :: true :: true :: BitCodec.encode ct).length
        simp only [List.length_cons]
    omega
  · let L23 := sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let hL23 := sLayPt_layW w (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let q23 : (smQ23 ℓ Pt).denote := (ReductionDsl.partyToBool par, ct)
    have hstep : (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v =
        2 * 38 + ((ndes w (aEnc ℓ Pt) hw L23 hL23).alloc q23 +
          (ndes w (aEnc ℓ Pt) hw L23 hL23).time q23) := by
      dsimp only [L, L23, v, q23, smQLOfQ, smQL, SpkSessCodec.sumL5, sLayPt,
        ndes, ndesSum, ndesSumAlloc, ndesSumTime]
      omega
    have hc23 := ndes_cost (enc := aEnc ℓ Pt) hw L23 hL23 q23
    rw [smQ23_layK_eq] at hc23
    have hle23 : (layEnc (aEnc ℓ Pt) L23 q23).length + 2 =
        (BitCodec.encode (.inl (.inr (par, ct)) : (SessG ℓ).Domain)).length := by
      rw [sLayPt_layEnc (smQ23 ℓ Pt) ⟨trivial, trivial⟩ q23]
      cases par
      · change (false :: BitCodec.encode ct).length + 2 =
          (false :: true :: false :: BitCodec.encode ct).length
        simp only [List.length_cons]
      · change (true :: BitCodec.encode ct).length + 2 =
          (false :: true :: true :: BitCodec.encode ct).length
        simp only [List.length_cons]
    omega
  · have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
    rw [smQL_layK_eq, henc] at hcost
    have hlen : (BitCodec.encode (.inr par : (SessG ℓ).Domain)).length = 2 := by
      cases par <;> rfl
    rw [hlen] at hcost ⊢
    exact hcost.trans (smQL_inr_cost_le ℓ)

private theorem htSharp_le_aux {ℓ w T m : Nat}
    (hT : 186 * m + 25000 * ℓ + w + 850000 ≤ T) :
    ((1 + (185 * m + 24000 * ℓ + w + 800020)) + 26 + 26) + 26 ≤ T - 3 := by
  refine Nat.le_sub_of_add_le ?_
  calc (((1 + (185 * m + 24000 * ℓ + w + 800020)) + 26 + 26) + 26) + 3
      = 185 * m + 24000 * ℓ + w + 800102 := by ring
    _ ≤ 186 * m + 25000 * ℓ + w + 850000 := by linarith
    _ ≤ T := hT

private theorem add_lD_eq_aux (k : Nat) : 3 + (1 + k + 78) = 4 + k + 78 := by
  omega

private theorem add_sub3_eq_aux {T : Nat} (hT3 : 3 ≤ T) : 3 + (T - 3) = T := by
  omega

/-- **Sharp `DesOK` for `smQDesCode`**: charges `186 * bs.length + 25000 * ℓ + w + 850000`
(`186 * n` on `Deliver`/`Inject` rather than `1461 * n`). -/
theorem smQDesCode_desOK_sharp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧
      vR = (e2eSessionCodec ℓ Pt).qenc q ∧
      Fits w bs.length ∧
      186 * bs.length + 25000 * ℓ + w + 850000 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (smQDesCode ℓ Pt w hw0 o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (smQDesLen ℓ Pt w hw0) HB T
      (e2eSessionCodec ℓ Pt).Q In := by
  set lD := sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + desPrologue.length + ([RAMInstr.const regQ 0]).length = o + 4 by
    simp [desPrologue]] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt) (o + 4))
  obtain ⟨ha1, ha23⟩ := blockAt_app haAll
    (Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumCode_length _)
  obtain ⟨ha2, ha3⟩ := blockAt_app ha23
    (Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumCode_length _)
  let tSharp : Nat → Nat := fun m => 185 * m + 24000 * ℓ + w + 800020
  let In0 : List Bool → (smQL ℓ Pt).denote → Prop := fun bs v =>
    ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧ v = smQLOfQ (Pt := Pt) q ∧ Fits w bs.length
  have hFOKN := sLayPt_desFOKN_sharp_keepSt (spec := spec) hw0 hPt (smQL ℓ Pt) rfl rfl M p
    (o + 4) HB tSharp In0
    (fun bs v ⟨q, hbs, hv, hfit⟩ => by
      subst hv
      have hcost := smQL_alloc_time_le (Pt := Pt) hw0 q
      refine ⟨hbs.trans (smQL_layEnc q).symm, hfit, ?_⟩
      dsimp only [tSharp]
      rw [hbs]
      omega)
    hdes
  have hF0 := desFOK_of_constZero_desFOKN hw0
    (by simpa [desPrologue] using h0) hFOKN (by decide)
  let In1 : List Bool → _ → Prop := fun bs v1 =>
    ∃ v0, In0 bs v0 ∧ Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 =>
    ∃ v1, In1 bs v1 ∧ Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal v1 = v2
  have hF1 := desFOK_assocSum_sharp (spec := spec) hw0 (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOK_assocSum_sharp (spec := spec) hw0 (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOK_assocSum_sharp (spec := spec) hw0 (len' := 1 + lD + 78) (In' := In)
    (by omega) (by omega) hF2 ha3
    (fun bs vR hvR => by
      obtain ⟨q, hbs, rfl, hfit, -⟩ := hIn bs vR hvR
      refine ⟨Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal
          (Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal (smQLOfQ q)),
        ⟨Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal (smQLOfQ q),
          ⟨smQLOfQ q, ⟨q, hbs, rfl, hfit⟩, rfl⟩, rfl⟩, ?_⟩
      rw [assoc5Val_eq_sharp, assoc5Val_smQLOfQ])
  have hDOK := Computational.Proofs.WordRAM.Compile.Codec.DesFOK.toDesOK
    (tD := fun m => ((1 + tSharp m) + 26 + 26) + 26)
    (T := T - 3) hpro hF3 rfl
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      exact htSharp_le_aux hT)
  simpa only [smQDesLen, add_lD_eq_aux lD, add_sub3_eq_aux hT3] using hDOK

theorem compReq_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compReq E (reSampEC f EC) (reSampC f cm) = compReq E EC cm := by
  induction cm <;> simp only [reSampC, compReq, *] <;> rfl

private theorem compLen_reSampC_aux {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compileComp.compLen E (reSampEC f EC) (reSampC f cm) = compileComp.compLen E EC cm := by
  induction cm <;> simp only [reSampC, compileComp.compLen, *] <;> rfl

theorem compLen_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compLen E (reSampEC f EC) (reSampC f cm) = compLen E EC cm :=
  compLen_reSampC_aux f E EC cm

/-- `reSampEC` + `reSampR` preserves `nativeRC` identically for every reduction `R`. -/
theorem nativeRC_reSampR_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    (R : CostedReduction O J G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF : Nat) :
    nativeRC E (reSampEC f EC) (reSampR f R) cc FB HB dst xI xS xF =
      nativeRC E EC R cc FB HB dst xI xS xF := by
  simp only [nativeRC, reSampR, compReq_reSampC, compLen_reSampC]

end SharpSmQDes

/-! ## 2. Sharp Answer-Cap `nativeQueryPrimOKNPt_cap` -/

section SharpQueryPrim

open Classical in
/-- Tag-local `PrimOKC` with sharp `tD cap` deserialization budget (`0 * |encode q|` inside `tD`)
and local guard equivalence `∀ x y, A g x y ↔ A₀ g x y`. -/
theorem queryPrimOKN_cap {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag) (cap : ℕ)
    (hAg : ∀ x y, A g x y ↔ A₀ g x y)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      Computational.Proofs.WordRAM.Compile.Codec.SerFOK (spec := wireSpec I) w M enc p o lS hb
        regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ cap ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD cap + 12) := by
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    rw [he]
    simpa using hdec x
  refine ⟨codeQueryN_length hlS hlG hlD, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD cap + 12, fun _ _ => le_rfl, ?_⟩⟩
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
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD cap + 12 := ⟨_, rfl⟩
  rw [← hY]
  let qEncG := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
  let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ cap ∧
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
    · obtain ⟨hIn, _, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN hw g x a ((hAg x a).mp ha) (hG₀ p _ hBG) hB3 hKD
        (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A g x a → (aEncG a).length ≤ L x := fun a ha => hL x a ha
  have hbsCap : ∀ a, A g x a → (bsf a).length ≤ cap := fun a ha => (hbsf a ha).2.1
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := det_seq (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, _⟩ := framePre_head hc
        obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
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
          Computational.Proofs.WordRAM.Compile.Codec.SerFPost regC regQ KeepS (tS x) OutS x
            (execs (qSeg1 (offs.headD 0)) c) c'))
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
      (tG (L x) + 4 + tD cap + 3) (fun c => pure (some (a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet a (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha)
    have := hmD (hbsCap a ha)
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
    have h3 := hmD (hbsCap a ha)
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
      (packBits w (aEncG a)).length + (tG (L x) + 4 + tD cap + 3) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD cap + 3) := by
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
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
    obtain ⟨_, _, h0, _, hbhp, hfit', -⟩ := hFP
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
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ (by rw [hY]; omega)⟩
  · simp only [obind_pure_some]
    exact guardRun_queryThen A g x (fun a => gK a (queryCfg (spec := wireSpec I) w
      (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hva, hc₂, hTP⟩
    subst v
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOut' _ _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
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
    have h2 := hbsCap a ha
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

/-- Point-width-polymorphic `PrimOKC` with per-tag `capf : I.Tag → ℕ` and sharp `ndesTD … (capf g)`. -/
theorem nativeQueryPrimOKNPt_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} (hw : 0 < w)
    (capf : I.Tag → ℕ) (g : I.Tag) (hcap : Fits w (capf g))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y) :
    PrimOKC (O := O) w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
          capf g')
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capf g))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12) := by
  let A : AnsPred I := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
      capf g'
  let A₀ : AnsPred I := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
      capf g
  exact queryPrimOKN_cap (O := O) (A := A) (A₀ := A₀)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) v ∧
        Fits w bs.length)
    hw g (capf g) (fun _ _ => Iff.rfl)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length (capf g))
    (sLayPtDesCode_length w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)))
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by rw [hbits x] at hws hn; exact ⟨hws, hn⟩)
    hdec
    (fun _ _ hblk =>
      lenGuardOK
        (fun g' _ y =>
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length)
        (fun _ _ _ => Iff.rfl)
        (fun g' x y => by rw [hsplit g' x y, List.length_append])
        hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw hPt (I.cod g) (hadm g) hno M p o hb hblk)
    (fun x y hy =>
      ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y,
       ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
    (fun x y hy => by
      rw [hsplit g x y, List.length_append]
      exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w)

end SharpQueryPrim

/-! ## 3. Per-Tag `spkOpCap`, All-Tag `QueryCode`s, `GsuppFiniteAll`, `compReq`, `RedGenOK1`, `DynKit`, and `himpl` -/

section AllTagQueryCodes

/-- Per-`SessOp` encoded-answer bit cap:
* `2048` on all fixed-width `≤ 672`-bit codomain ops (including `.chainStep` and `.deriveMsgKeys`
  inside the 25,000-jump skip loop, keeping `25000 * ndesTD ... 2048 < 2 ^ 34`);
* `32 * ℓ + 2 ^ 20` on `.sym .aes256CbcEnc`, `2 ^ 21` on `.spqr .spqrBraidSend`, `2 ^ 18` on
  `.grp .ptEncBytes`, `2 ^ 24` on other `.spqr` ops, and `64 * ℓ + 2 ^ 26` on `.sym .aes256CbcDec`
  and `.sym .signalMsgEncode`. -/
@[expose] def spkOpCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc => 32 * ℓ + 2 ^ 20
  | .sym .aes256CbcDec => 64 * ℓ + 2 ^ 26
  | .sym .signalMsgEncode => 64 * ℓ + 2 ^ 26
  | .grp .ptEncBytes => 2 ^ 18
  | .spqr .spqrBraidSend => 2 ^ 21
  | .spqr _ => 2 ^ 24
  | _ => 2048

theorem spkOpCap_le (ℓ : ℕ) (o : SessOp) : spkOpCap ℓ o ≤ 64 * ℓ + 2 ^ 26 := by
  rcases o with o | o | o | _ | _ | _ | _
  · cases o <;> dsimp only [spkOpCap] <;> omega
  · cases o <;> dsimp only [spkOpCap] <;> omega
  · cases o <;> dsimp only [spkOpCap] <;> omega
  all_goals dsimp only [spkOpCap]; omega

/-- Per-tag answer cap on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfCap (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => spkOpCap ℓ .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => spkOpCap ℓ (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => spkOpCap ℓ (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => spkOpCap ℓ .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => spkOpCap ℓ (.curve o)
  | .inl ⟨.inr o, _⟩ => spkOpCap ℓ (.spqr o)
  | .inr (.inl _) => 2048
  | .inr (.inr _) => 2 ^ 18

/-- Per-tag answer cap on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseCap (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => spkOpCap ℓ .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => spkOpCap ℓ (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => spkOpCap ℓ (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => spkOpCap ℓ .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => spkOpCap ℓ (.curve o)
  | .inl ⟨.inr o, _⟩ => spkOpCap ℓ (.spqr o)
  | .inr (.inl _) => 2048
  | .inr (.inr g₀) => nomatch g₀

theorem sessBasePtPrfCap_le (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    sessBasePtPrfCap ℓ g ≤ 64 * ℓ + 2 ^ 26 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (_ | _)
  · exact nomatch h
  · exact spkOpCap_le ℓ .ptEnc
  · exact spkOpCap_le ℓ (.sym o)
  · exact spkOpCap_le ℓ (.grp o)
  · exact spkOpCap_le ℓ .ptDec
  · exact spkOpCap_le ℓ (.curve o)
  · exact spkOpCap_le ℓ (.spqr o)
  · dsimp only [sessBasePtPrfCap]; omega
  · dsimp only [sessBasePtPrfCap]; omega

theorem sessCoinBaseCap_le (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) :
    sessCoinBaseCap ℓ g ≤ 64 * ℓ + 2 ^ 26 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (_ | g₀)
  · exact nomatch h
  · exact spkOpCap_le ℓ .ptEnc
  · exact spkOpCap_le ℓ (.sym o)
  · exact spkOpCap_le ℓ (.grp o)
  · exact spkOpCap_le ℓ .ptDec
  · exact spkOpCap_le ℓ (.curve o)
  · exact spkOpCap_le ℓ (.spqr o)
  · dsimp only [sessCoinBaseCap]; omega
  · exact nomatch g₀

theorem sessBasePtPrf_adm (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    adm ℓ Pt ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).cod g) = true := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch h
  · rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · rfl
  · rfl
  · rfl
  · exact spqrCod_adm o
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · rfl
  · rfl

theorem sessCoinBase_adm (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) :
    adm ℓ Pt ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g) = true := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch h
  · rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · rfl
  · rfl
  · rfl
  · exact spqrCod_adm o
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · rfl
  · exact nomatch g₀

/-- Per-tag `AnsPred` on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessBasePtPrfCap ℓ g

/-- Per-tag `AnsPred` on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessCoinBaseCap ℓ g

private theorem sessBasePtPrf_ans_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g' : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).dom g').denote)
    (y : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).cod g').denote)
    (hno : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).cod g').NoTbl) :
    primAddAnsBits
        ((sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).toQ g' x)
        ((sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).ansFwd g' x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt
          ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt)).cod g')
          hno)
        y := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch h
  · exact (sLay_layEnc PK hno y).symm
  · exact (symCod_layEnc o hno y).symm
  · exact (grpCod_layEnc o hno y).symm
  · exact (sLay_layEnc (.opt PtT) hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (spqrCod_layEnc o hno y).symm
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact (sLay_layEnc PtT hno y).symm
  · exact (sLay_layEnc BV256 hno y).symm

theorem sessBasePtPrf_pair_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    let B := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := B.domCodec
    letI := B.pairCodec
    let J_rs := reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
    ∀ (g' : J_rs.Tag) (x : (J_rs.dom g').denote) (y : (J_rs.cod g').denote),
      BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : J_rs.Tag, (J_rs.dom g'').denote),
          (wireSpec J_rs).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : J_rs.Tag, (J_rs.dom g'').denote) ++
          layEnc (aEnc ℓ Pt)
            (sLayPt ℓ Pt (J_rs.cod g')
              (adm_noTbl (J_rs.cod g') (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g')))
            y := by
  intro B
  let _ := B.domCodec
  let _ := B.pairCodec
  intro J_rs g' x y
  rw [sLayPt_layEnc_eq_sLay]
  have hsp : ∀ (q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)
      (a : (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q),
      BitCodec.encode (⟨q, a⟩ :
          Σ q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain,
            (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q) =
        BitCodec.encode q ++ primAddAnsBits q a := by
    rintro (p | wq) a
    · exact sessPrimAdd_encode_inl p a
    · exact sessPrimAdd_encode_inr (W := PtPrfG Pt) wq a _
        (singleOracleSigma_encode_split (Q := Pt) (R := BitVec 256) wq a)
  change BitCodec.encode (⟨B.toQ g' x, B.ansFwd g' x y⟩ :
      Σ q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain,
        (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q) =
    BitCodec.encode (B.toQ g' x) ++ _
  rw [hsp (B.toQ g' x) (B.ansFwd g' x y)]
  exact congrArg (BitCodec.encode (B.toQ g' x) ++ ·)
    (sessBasePtPrf_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x y _)

private theorem sessCoinBase_ans_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g' : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag)
    (x : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g').denote)
    (y : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g').denote)
    (hno : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g').NoTbl) :
    (instBitCodecSessCod ℓ Pt
        ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ g' x).1).encode
        ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).ansFwd g' x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g') hno)
        y := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch h
  · exact (sLay_layEnc PK hno y).symm
  · exact (symCod_layEnc o hno y).symm
  · exact (grpCod_layEnc o hno y).symm
  · exact (sLay_layEnc (.opt PtT) hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (spqrCod_layEnc o hno y).symm
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact (sLay_layEnc PtT hno y).symm
  · exact nomatch g₀

theorem sessCoinBase_pair_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    let B := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := B.domCodec
    letI := B.pairCodec
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
    ∀ (g' : J_rs.Tag) (x : (J_rs.dom g').denote) (y : (J_rs.cod g').denote),
      BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : J_rs.Tag, (J_rs.dom g'').denote),
          (wireSpec J_rs).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : J_rs.Tag, (J_rs.dom g'').denote) ++
          layEnc (aEnc ℓ Pt)
            (sLayPt ℓ Pt (J_rs.cod g')
              (adm_noTbl (J_rs.cod g') (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g')))
            y := by
  intro B
  let _ := B.domCodec
  let _ := B.pairCodec
  intro J_rs g' x y
  rw [sLayPt_layEnc_eq_sLay]
  change BitCodec.encode (B.toQ g' x) ++
      (instBitCodecSessCod ℓ Pt (B.toQ g' x).1).encode (B.ansFwd g' x y) =
    BitCodec.encode (B.toQ g' x) ++ _
  exact congrArg (BitCodec.encode (B.toQ g' x) ++ ·)
    (sessCoinBase_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x y _)

/-- Build a single-tag `QueryCode` tuple with sharp `ndesTD … cap` (`0 * |encode q|` inside `tD`). -/
@[expose] def mkCapTagEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T)} (B : WireBij T J)
    (w : ℕ) (hw0 : 0 < w) {g : J.Tag} (cap : ℕ)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl) :
    Gen × ℕ × ℕ × ((J.dom g).denote → ℕ) :=
  (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode w hw0 (J.cod g) hcod) (5 + S0.len + 5) 5,
   (5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J.cod g) hcod + 12,
   1,
   fun x =>
     let Lx := (BitCodec.encode (B.toQ g x)).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 +
       ndesTD (sLayPt ℓ Pt (J.cod g) hcod) w cap + 12)

/-- Complete all-tag `QueryCode` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)` with sharp
per-tag answer caps `sessBasePtPrfCap ℓ`. -/
@[expose] def sessBasePtPrfQueryCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCode (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) :=
  let B := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  let entry : (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).Tag) →
      Gen × ℕ × ℕ × (((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).dom g).denote → ℕ)
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ .ptEnc)
          (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.sym o))
          (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.grp o))
          (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ .ptDec)
          (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.curve .decEncCheck))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.curve .checkRatchetKeyOnCurve))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          mkCapTagEntry B w hw0 (spkOpCap ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              mkCapTagEntry B w hw0 (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        mkCapTagEntry B w hw0 2048
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr ()) =>
        mkCapTagEntry B w hw0 (2 ^ 18)
          (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial
  { gQ := fun g => (entry g).1
    lQ := fun g => (entry g).2.1
    rQ := fun g => (entry g).2.2.1
    XQ := fun g => (entry g).2.2.2 }

/-- Complete all-tag `QueryCode` for `sessCoinBaseIface` with sharp per-tag answer caps
`sessCoinBaseCap ℓ` (using `pre := []` on `sessPrimSpec ℓ Pt`). -/
@[expose] def sessCoinBaseQueryCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCode (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  let B := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  let entry : (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
      Gen × ℕ × ℕ × (((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote → ℕ)
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ .ptEnc)
          (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.sym o))
          (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.grp o))
          (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ .ptDec)
          (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.curve .decEncCheck))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCap ℓ (.curve .checkRatchetKeyOnCurve))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          mkCapTagEntry B w hw0 (spkOpCap ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              mkCapTagEntry B w hw0 (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        mkCapTagEntry B w hw0 2048
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => nomatch g₀
  { gQ := fun g => (entry g).1
    lQ := fun g => (entry g).2.1
    rQ := fun g => (entry g).2.2.1
    XQ := fun g => (entry g).2.2.2 }

theorem sessBasePtPrfQueryCode_ok (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      w M (aEnc ℓ Pt) (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt)) f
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
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        w M (aEnc ℓ Pt) (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0 (g := g)
          (sessBasePtPrfCap ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).1
        (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0 (g := g)
          (sessBasePtPrfCap ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).2.1
        1 (fun _ => Comp.query g (.var .zero))
        (fun x =>
          Bmul * J_rs.qCost g +
            (mkCapTagEntry (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)) w hw0 (g := g)
              (sessBasePtPrfCap ℓ g) S0
              (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).2.2.2 x) := fun g hno S0 hbits =>
    PrimOKC.mono_time
      (nativeQueryPrimOKNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        hw0 (sessBasePtPrfCap ℓ) g (fits_mono (sessBasePtPrfCap_le ℓ g) hcap) hPt
        (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hbits (hdec g) hsplit)
      (fun _ => Nat.le_add_left _ _)
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · have hG : (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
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
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
    · have ho' : o = .spqrChainAddEpoch := by
        cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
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
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
  · exact htag (.inr (.inr ())) rfl (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])

theorem sessCoinBaseQueryCode_ok (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      w M (aEnc ℓ Pt) (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
  have hDomLaw := coin_prim_domain ℓ Pt hLaw
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hsplit := sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g)
        (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        w M (aEnc ℓ Pt) (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0 (g := g)
          (sessCoinBaseCap ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))).1
        (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0 (g := g)
          (sessCoinBaseCap ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))).2.1
        1 (fun _ => Comp.query g (.var .zero))
        (fun x =>
          Bmul * J_rs.qCost g +
            (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0 (g := g)
              (sessCoinBaseCap ℓ g) S0
              (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))).2.2.2 x) := fun g hno S0 hbits =>
    PrimOKC.mono_time
      (nativeQueryPrimOKNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        hw0 (sessCoinBaseCap ℓ) g (fits_mono (sessCoinBaseCap_le ℓ g) hcap) hPt
        (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hbits (hdec g) hsplit)
      (fun _ => Nat.le_add_left _ _)
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · have hG : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0
            (g := .inl ⟨.inr o, h⟩) (spkOpCap ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))).1 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]; simp only [ho, ↓reduceDIte]
      have hL : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0
            (g := .inl ⟨.inr o, h⟩) (spkOpCap ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))).2.1 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]; simp only [ho, ↓reduceDIte]
      have hR : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr o, h⟩) = 1 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]; simp only [ho, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0
            (g := .inl ⟨.inr o, h⟩) (spkOpCap ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))).2.2.2 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]; simp only [ho, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
    · have ho' : o = .spqrChainAddEpoch := by
        cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      have hG : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0
            (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩) (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).1 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hL : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0
            (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩) (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.1 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hR : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 1 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0
            (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩) (spkOpCap ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.2.2 := by
        dsimp only [reSampQC, sessCoinBaseQueryCode]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] ())
  · exact nomatch g₀

/-! ### `GsuppFiniteAll` from `LawfulBitCodec Pt` -/

theorem gsuppFiniteAll_of_layEnc_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt) {ιT : Type} {T : OracleSpec ιT} {I : Iface (atomicSig ℓ Pt) T}
    (hadm : ∀ g : I.Tag, adm ℓ Pt (I.cod g) = true) (capf : I.Tag → ℕ) :
    GsuppFiniteAll I
      (fun g _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y).length ≤
          capf g) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_
  have hno := adm_noTbl (I.cod g) (hadm g)
  have hLawCod := Ty.lawful_bitCodec (atomicSig_lawful ℓ Pt hLaw) (I.cod g) hno
  have hinj : Function.Injective ((I.cod g).bitCodec hno).encode := by
    intro y1 y2 h12
    have h1 := hLawCod y1 []
    have h2 := hLawCod y2 []
    rw [h12, h2] at h1
    exact (Prod.mk.inj (Option.some.inj h1)).1.symm
  refine ((List.finite_length_le Bool (capf g)).preimage hinj.injOn).subset ?_
  intro y hy
  show (((I.cod g).bitCodec hno).encode y).length ≤ capf g
  rw [← sLayPt_layEnc (I.cod g) hno y]
  exact hy

theorem sessBasePtPrf_gsuppFiniteAll {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt))
        (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0))
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) :=
  gsuppFiniteAll_of_layEnc_cap
    (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))
    hLaw (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) (sessBasePtPrfCap ℓ)

theorem sessCoinBase_gsuppFiniteAll {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam) :=
  gsuppFiniteAll_of_layEnc_cap
    (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
    hLaw (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) (sessCoinBaseCap ℓ)

/-! ### `compNodes` & `compReq ≤ 224 * R.size` across `liftC` and `dropSamplePtC` -/

theorem exprNodes_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (e : Expr O Γ t), exprNodes (e.renameM f) = exprNodes e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a | _, _, _, f, .not a
  | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a | _, _, _, f, .inr a
  | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a | _, _, _, f, .op _ a => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM _ b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b,
        exprNodes_renameM f c]
  | _, _, _, f, .caseOpt a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b,
        exprNodes_renameM _ c]
  | _, _, _, f, .caseSum a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM _ b,
        exprNodes_renameM _ c]
  | _, _, _, f, .foldrB _ a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b,
        exprNodes_renameM _ c]

theorem compNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (c : Comp O I Γ t), compNodes (c.renameM f) = compNodes c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e]
  | _, _, _, f, .bind c k => by
      simp only [Comp.renameM, compNodes, compNodes_renameM f c, compNodes_renameM _ k]
  | _, _, _, f, .ite b c d => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f b, compNodes_renameM f c,
        compNodes_renameM f d]
  | _, _, _, f, .caseOpt e n s => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e, compNodes_renameM f n,
        compNodes_renameM _ s]
  | _, _, _, f, .caseSum e l r => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e, compNodes_renameM _ l,
        compNodes_renameM _ r]
  | _, _, _, f, .iter _ e body | _, _, _, f, .findM _ e body | _, _, _, f, .anyM _ e body
  | _, _, _, f, .mapM _ e body => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e, compNodes_renameM _ body]
  | _, _, _, f, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f l, compNodes_renameM _ p,
        exprNodes_renameM _ mk]
  | _, _, _, f, .foldM _ l z fn => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f l, exprNodes_renameM f z,
        compNodes_renameM _ fn]

theorem exprNodes_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ exprNodes e := by
  cases e <;> simp only [exprNodes] <;> omega

theorem exprNodes_le_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprNodes e ≤ e.size := by
  induction e with
  | nat n => simpa only [exprNodes, Expr.size] using one_le_bits n
  | mulK k a ih | divK k a ih | modK k a ih =>
      have := one_le_bits k; simp only [exprNodes, Expr.size]; omega
  | _ => simp only [exprNodes, Expr.size]; omega

theorem compNodes_le_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes c ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have := exprNodes_le_size e; simp only [compNodes, Comp.size]; omega
  | bind _ _ _ _ => simp only [compNodes, Comp.size]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
      have := exprNodes_le_size b; simp only [compNodes, Comp.size]; omega
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := exprNodes_le_size e; simp only [compNodes, Comp.size]; omega
  | consumeFirstM _ l _ mk _ =>
      have := exprNodes_le_size l; have := exprNodes_le_size mk
      simp only [compNodes, Comp.size]; omega
  | foldM _ l z _ _ =>
      have := exprNodes_le_size l; have := exprNodes_le_size z
      simp only [compNodes, Comp.size]; omega

theorem exprNodes_inlOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprNodes (e.inlOps (O₂ := O₂)) = exprNodes e := by
  induction e with
  | op o a ih =>
      dsimp only [Expr.inlOps, Ops.sum, Sum.elim]
      exact congrArg (1 + ·) ih
  | _ => simp only [Expr.inlOps, exprNodes, *]

theorem exprNodes_inrOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₂ Γ t) : exprNodes (e.inrOps (O₁ := O₁)) = exprNodes e := by
  induction e with
  | op o a ih =>
      dsimp only [Expr.inrOps, Ops.sum, Sum.elim]
      exact congrArg (1 + ·) ih
  | _ => simp only [Expr.inrOps, exprNodes, *]

private theorem compNodes_guardQ_le {S : Sig} {O : Ops S} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I' : Iface S T₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compNodes (guardQ tbl e c) ≤ max (1 + exprNodes e) (compNodes c) := by
  unfold guardQ
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem exprNodes_postE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : OpQ O T' o) (Γ : List (Ty S)) :
    exprNodes (io.postE Γ) = exprNodes io.post :=
  exprNodes_renameM top2Ren io.post

theorem compNodes_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compNodes (liftE I Emb tbl stbl e) ≤ 16 * exprNodes e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [liftE, compNodes, exprNodes]
  | Γ, _, .op o a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      split_ifs with h
      · have hp : exprNodes (((tbl o).get h).postE Γ) ≤ 4 :=
          (exprNodes_postE ((tbl o).get h) Γ).le.trans (hpost o h)
        dsimp only [compNodes, exprNodes]
        exact (Nat.add_le_add (Nat.add_le_add le_rfl iha)
          (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl hp))).trans (by omega)
      · refine (compNodes_guardQ_le tbl (.op o a) _).trans ?_
        simp only [compNodes, exprNodes]; omega
  | _, _, .mulK k a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.mulK k a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .divK k a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.divK k a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .modK k a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.modK k a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .not a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.not a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .fst a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.fst a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .snd a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.snd a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, .sum u₁ u₂, .inl a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (t := .sum u₁ u₂) (.inl a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, .sum u₁ u₂, .inr a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (t := .sum u₁ u₂) (.inr a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .some a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.some a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .len a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.len a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .tconst a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.tconst a) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .add a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.add a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .sub a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.sub a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .lt a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.lt a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .eqN a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.eqN a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .and a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.and a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .pair a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.pair a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .cons a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.cons a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .take a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.take a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .appendL K a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.appendL K a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .tget a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.tget a b) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .letE a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.letE a b) _).trans ?_
      simp only [compNodes, exprNodes]; omega
  | _, _, .findB K a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.findB K a b) _).trans ?_
      simp only [compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .anyB K a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.anyB K a b) _).trans ?_
      simp only [compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .mapB K a b => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.mapB K a b) _).trans ?_
      simp only [compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .ite a b c => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.ite a b c) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .caseOpt a b c => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.caseOpt a b c) _).trans ?_
      simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .caseSum a b c => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.caseSum a b c) _).trans ?_
      simp only [compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .foldrB K a b c => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.foldrB K a b c) _).trans ?_
      simp only [Comp.wk2, compNodes_renameM, compNodes, exprNodes]; omega
  | _, _, .tset a b c => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le tbl (.tset a b c) _).trans ?_
      simp only [Comp.wk2, compNodes_renameM, compNodes, exprNodes]; omega

theorem compNodes_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compNodes (liftC I Emb tbl stbl c) ≤ 32 * compNodes c
  | _, _, .ret e => by
      have he := compNodes_liftE_le I Emb tbl stbl hpost e
      simp only [liftC, compNodes]; omega
  | _, _, .bind c k => by
      have ihc := compNodes_liftC_le I Emb tbl stbl hpost c
      have ihk := compNodes_liftC_le I Emb tbl stbl hpost k
      simp only [liftC, compNodes]; omega
  | _, _, .ite b c d => by
      have hb := compNodes_liftE_le I Emb tbl stbl hpost b
      have ihc := compNodes_liftC_le I Emb tbl stbl hpost c
      have ihd := compNodes_liftC_le I Emb tbl stbl hpost d
      simp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .caseOpt e n s => by
      have he := compNodes_liftE_le I Emb tbl stbl hpost e
      have ihn := compNodes_liftC_le I Emb tbl stbl hpost n
      have ihs := compNodes_liftC_le I Emb tbl stbl hpost s
      simp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .caseSum e l r => by
      have he := compNodes_liftE_le I Emb tbl stbl hpost e
      have ihl := compNodes_liftC_le I Emb tbl stbl hpost l
      have ihr := compNodes_liftC_le I Emb tbl stbl hpost r
      simp only [liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .sample s e => by
      have he := compNodes_liftE_le I Emb tbl stbl hpost e
      have hp := exprNodes_pos e
      change compNodes (liftC I Emb tbl stbl (.sample s e)) ≤ 32 * (1 + exprNodes e)
      simp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs)]
        by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
        · simp only [hq, ↓reduceIte, compNodes]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]
          omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
      · rw [dite_eq_right_of_eq_false (eq_false hs)]
        by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
        · simp only [hq, ↓reduceIte, compNodes]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]
          omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | _, _, .query g e => by
      have he := compNodes_liftE_le I Emb tbl stbl hpost e
      have hp := exprNodes_pos e
      change compNodes (liftC I Emb tbl stbl (.query g e)) ≤ 32 * (1 + exprNodes e)
      simp only [liftC]
      by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
      · simp only [hq, ↓reduceIte, compNodes]
        dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]
        omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | _, _, .iter _ e body => by
      have he := compNodes_liftE_le I Emb tbl stbl hpost e
      have ih := compNodes_liftC_le I Emb tbl stbl hpost body
      simp only [liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .findM _ l p => by
      have hl := compNodes_liftE_le I Emb tbl stbl hpost l
      have ih := compNodes_liftC_le I Emb tbl stbl hpost p
      simp only [liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .anyM _ l p => by
      have hl := compNodes_liftE_le I Emb tbl stbl hpost l
      have ih := compNodes_liftC_le I Emb tbl stbl hpost p
      simp only [liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .mapM _ l fn => by
      have hl := compNodes_liftE_le I Emb tbl stbl hpost l
      have ih := compNodes_liftC_le I Emb tbl stbl hpost fn
      simp only [liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := compNodes_liftE_le I Emb tbl stbl hpost l
      have hmk := compNodes_liftE_le I Emb tbl stbl hpost mk
      have ih := compNodes_liftC_le I Emb tbl stbl hpost p
      simp only [liftC]
      split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .foldM _ l z fn => by
      have hl := compNodes_liftE_le I Emb tbl stbl hpost l
      have hz := compNodes_liftE_le I Emb tbl stbl hpost z
      have ih := compNodes_liftC_le I Emb tbl stbl hpost fn
      simp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega

theorem compNodes_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compNodes (dropSamplePtC c h) = compNodes c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq c h.1,
        compNodes_dropSamplePtC_eq k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq c h.1,
        compNodes_dropSamplePtC_eq d h.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq b h]
  | _, _, .consumeFirstM _ _ p _, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq p h]
  | _, _, .foldM _ _ _ fn, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq fn h]

private theorem opQ_map_inl_nodes {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inlOps _

private theorem opQ_map_inr_nodes {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inrOps _

private theorem opQTbl_sum_post_exprNodes {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inl_nodes (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inr_nodes (t₂ o) ho h).le.trans (h₂ o ho)

private theorem sessTbl_post_exprNodes {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes _ _
    (opQTbl_sum_post_exprNodes _ _
      (opQTbl_sum_post_exprNodes _ _
        (opQTbl_sum_post_exprNodes _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes _ _
            (fun o _ => by
              cases o
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl, Option.get,
                exprNodes]
              omega)
            (fun _ _ => by
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.get,
                exprNodes]
              omega)))
        (fun _ _ => by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]
          omega))
      (opQTbl_sum_post_exprNodes _ _
        (fun o _ => by
          cases o
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl, Option.get,
            exprNodes]
          omega)
        (fun o _ => by
          cases o <;>
            (dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, Option.get,
              exprNodes]; omega))))
    (fun _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]
      omega)

private theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ : I.Tag => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true c, queriesIn_true k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true b

theorem sessPrimImpl_encode_le_spkOpCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ spkOpCap ℓ q.1 := by
  have hshort := (shortAnsAt_sessPrimSigma_iff ℓ (sessPrimAnsBudget ℓ) q a).mp
    (sessPrimImpl_shortAnsAt ℓ Pt hPt512 C K Dh encPt encT decT lam q a ha)
  rcases q with ⟨o, x⟩
  rcases o with o | o | o | _ | _ | o | _
  · cases o with
    | sessionKeyPairGen =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_prod_len, encode_publicKey_len, encode_bitVec_length]; decide
    | sessionRootCreateChain =>
        change (BitCodec.encode a).length ≤ 2048
        refine (encode_option_len_le a 512 fun p _ => ?_).trans (by decide)
        rw [encode_prod_len, encode_bitVec_length, encode_bitVec_length]
    | chainStep =>
        change (BitCodec.encode a).length ≤ 2048
        refine (encode_option_len_le a 544 fun p _ => ?_).trans (by decide)
        rw [encode_prod_len, encode_prod_len, encode_bitVec_length, encode_bitVec_length,
          encode_bitVec_length]
    | deriveMsgKeys =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_bitVec_length,
          encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]; decide
    | aes256CbcEnc =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨k, iv, pt⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .aes256CbcEnc) (k, iv, pt))).length ≤ 32 * ℓ + 2 ^ 20
        dsimp only [SessOp.eval, SessionPrim.symEval]
        rw [encode_bv8_list_len]
        simp only [List.length_take]
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | aes256CbcDec =>
        change (BitCodec.encode a).length ≤ 64 * ℓ + 2 ^ 26
        refine (encode_option_len_le a (8 * ℓ) fun p _ => ?_).trans (by omega)
        rw [encode_plain_len]
    | signalMsgEncode =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .signalMsgEncode) ((msgVer, rk, ctr, prevCtr), ct, pqMsg, addr?, idS, idR,
            macKey))).length ≤ 64 * ℓ + 2 ^ 26
        dsimp only [SessOp.eval, SessionPrim.symEval]
        rw [encode_bv8_list_len]
        simp only [List.length_take]
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | signalMsgVerifyMac =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_bool_length]; decide
    | hmacSha256Op _ =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_bitVec_length]; decide
    | aes256EncBlock =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_bitVec_length]; decide
    | aes256DecBlock =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_bitVec_length]; decide
  · cases o with
    | ptBase | ptLam | ptDh => exact (hPt512 a).trans (by dsimp only [spkOpCap]; omega)
    | ptIsZero | ptEq =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_bool_length]; decide
    | ptEncBytes =>
        dsimp only [sessPrimAnsBudget, spkOpCap] at hshort ⊢
        omega
    | extractPrfTag =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_bitVec_length]; decide
    | rootExpandPrg =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_prod_len, encode_bitVec_length, encode_bitVec_length]; decide
  · cases o <;> (dsimp only [sessPrimAnsBudget, spkOpCap] at hshort ⊢; omega)
  · change (BitCodec.encode a).length ≤ 2048
    rw [encode_publicKey_len]; decide
  · change (BitCodec.encode a).length ≤ 2048
    exact (encode_option_len_le a 512 fun p _ => hPt512 p).trans (by decide)
  · change (BitCodec.encode a).length ≤ 2048
    rw [encode_bool_length]; decide
  · exact (hPt512 a).trans (by dsimp only [spkOpCap]; omega)

private theorem wireBij_support_ansFwd_dec_aux {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    {ιM : Type} {M : OracleSpec ιM} (sim : QueryImpl (unifSpec + W) (OracleComp M))
    {J : Iface S (unifSpec + W)} (B : WireBij W J) (g : J.Tag) (x : (J.dom g).denote)
    {q0 : (unifSpec + W).Domain} (hq : q0 = .inr (B.toQ g x))
    (dec0 : (unifSpec + W).Range q0 → (J.cod g).denote)
    (hdec : HEq dec0 (B.ansBack g x))
    (u : (unifSpec + W).Range q0) (hu : u ∈ support (sim q0)) :
    ∃ (u' : W.Range (B.toQ g x)),
      u' ∈ support (sim (.inr (B.toQ g x))) ∧ B.ansFwd g x (dec0 u) = u' := by
  subst hq
  cases eq_of_heq hdec
  exact ⟨u, hu, B.fwd_back g x u⟩

private theorem wireBij_support_ansFwd_dec {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    {ιM : Type} {M : OracleSpec ιM} (sim : QueryImpl (unifSpec + W) (OracleComp M))
    {J : Iface S (unifSpec + W)} (B : WireBij W J) (g : J.Tag) (x : (J.dom g).denote)
    (u : (unifSpec + W).Range (J.enc g x)) (hu : u ∈ support (sim (J.enc g x))) :
    ∃ (u' : W.Range (B.toQ g x)),
      u' ∈ support (sim (.inr (B.toQ g x))) ∧ B.ansFwd g x (J.dec g x u) = u' :=
  wireBij_support_ansFwd_dec_aux sim B g x (B.enc_eq g x) (J.dec g x) (B.dec_heq g x) u hu

private theorem sessBasePtPrf_toQ_cap (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g' : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).Tag)
    (x' : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).dom g').denote) :
    (match (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).toQ g' x' with
      | .inl q => spkOpCap ℓ q.1
      | .inr _ => 256) ≤ sessBasePtPrfCap ℓ g' := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch h
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact le_rfl
  · dsimp only [sessBaseWireBij, LiftCompileSessPt.sessPtWireBij, LiftCompileSessPt.sessPtToQ,
      WireBij.lift, extractPtPrfBaseWireBij, sessBasePtPrfCap]
    decide

private theorem sessCoinBase_toQ_cap (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g' : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag)
    (x' : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g').denote) :
    spkOpCap ℓ ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ g' x').1 ≤
      sessCoinBaseCap ℓ g' := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch h
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact le_rfl
  · exact nomatch g₀

theorem sessBasePtPrf_himpl_all {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)
          (J.enc g' x')) →
      sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) := by
  intro J g' x' u hu
  let B := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  obtain ⟨u', hu', hfwd⟩ := wireBij_support_ansFwd_dec
    ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)) B g' x' u hu
  show (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J.cod g') _) (J.dec g' x' u)).length ≤
    sessBasePtPrfCap ℓ g'
  rw [sLayPt_layEnc_eq_sLay,
    ← sessBasePtPrf_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) _, hfwd]
  clear hfwd
  have hcap := sessBasePtPrf_toQ_cap ℓ Pt C K Dh encPt encT decT lam g' x'
  revert u' hu' hcap
  cases B.toQ g' x' with
  | inl q =>
    intro u' hu' hcap
    have hmem : u' ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q) :
        OracleComp (unifSpec + PtPrfG Pt) _) := hu'
    rw [← liftComp_eq_liftM, support_liftComp] at hmem
    exact (sessPrimImpl_encode_le_spkOpCap hPt512 C K Dh encPt encT decT lam q u' hmem).trans hcap
  | inr wq =>
    intro u' _ hcap
    let u0 : BitVec 256 := u'
    change (BitCodec.encode u0).length ≤ _
    rw [encode_bitVec_length]
    exact hcap

theorem sessCoinBase_himpl_all {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + sessPrimSpec ℓ Pt).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin (J.enc g' x')) →
      sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) := by
  intro J g' x' u hu
  let B := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  obtain ⟨u', hu', hfwd⟩ := wireBij_support_ansFwd_dec
    ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin) B g' x' u hu
  show (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J.cod g') _) (J.dec g' x' u)).length ≤
    sessCoinBaseCap ℓ g'
  rw [sLayPt_layEnc_eq_sLay,
    ← sessCoinBase_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) _, hfwd]
  exact (sessPrimImpl_encode_le_spkOpCap hPt512 C K Dh encPt encT decT lam
    (B.toQ g' x') u' hu').trans
    (sessCoinBase_toQ_cap ℓ Pt C K Dh encPt encT decT lam g' x')

/-- `compQFit A (fun _ _ => True)` holds vacuously on every computation and environment. -/
theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => by dsimp only [compQFit]; split_ifs <;> exact compQFit_true A _ ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_true A n ρ
      | some x => exact compQFit_true A s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl x => exact compQFit_true A l (.cons x ρ)
      | inr y => exact compQFit_true A r (.cons y ρ)
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ fn, ρ => fun _ _ x _ acc _ => compQFit_true A fn (.cons x (.cons acc ρ))

end AllTagQueryCodes

/-! ## 4. `wOpSamp` Query-Bound Variants of `compileSessBaseAdv_runAdv` and `compileSessCoinBase_runCoin` -/

section WOpSampBridges

end WOpSampBridges

/-! ## 5. Concrete `mkSpkSessBaseParams`, `mkSpkSessCoinParams`, and `SimHoles` Reducers -/

section SimHolesReducers

@[expose] def spkSessFB : ℕ := 512

@[expose] def spkSessDst : ℕ := 2

@[expose] def spkSessHB (n : ℕ) : ℕ := n + 2 ^ 36

@[expose] def spkSessRespCap (ℓ : ℕ) : ℕ := 128 * ℓ + 2 ^ 27

@[expose] def spkSessTD (ℓ n : ℕ) : ℕ := 256 * n + 32768 * ℓ + 2 ^ 22

@[expose] def spkSessTS (ℓ : ℕ) : ℕ := 128 * spkSessRespCap ℓ + 2 ^ 24

@[expose] def spkSessXI (ℓ q n : ℕ) : ℕ := 64 * n + 2 ^ 17 * ℓ + 2 ^ 38 * (q + 1)

@[expose] def spkSessXS (ℓ q n : ℕ) : ℕ := 640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1)

@[expose] def spkSessXF (ℓ q n : ℕ) : ℕ := 64 * n + 2 ^ 17 * ℓ + 2 ^ 32 * (q + 1)

@[expose] def spkSessDelta (ℓ q n : ℕ) : ℕ := 1024 * n + 2 ^ 18 * ℓ + 2 ^ 41 * (q + 1)

/-- Input-type obligations on `rIn` for `sessGameCodecCode` (`BV256`, `BV256 × BV256`, and
`BV256 × (BV256 × BV256)`). -/
structure SpkFlatInputTy (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote] : Prop where
  hadm : adm ℓ Pt rIn = true
  hno : layNoNatTag (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) = true
  hdes_eq : ∀ hw0 o,
    (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o =
      (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o
  hdesLen_eq : ∀ hw0,
    (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn =
      (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn
  henc : ∀ x : rIn.denote,
    BitCodec.encode x = (rIn.bitCodec (adm_noTbl rIn hadm)).encode x ∧
    (BitCodec.encode x).length ≤ 1024 ∧
    4 + ndesTD (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) w (BitCodec.encode x).length ≤ spkSessTD ℓ n

end SimHolesReducers

end Computational.Proofs.WordRAM.Session.SpkSessQuery
