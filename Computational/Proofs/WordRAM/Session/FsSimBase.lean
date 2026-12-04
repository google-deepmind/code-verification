/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsCompileCodeInst, QueryCode tables, and nativeRC2 appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import RedHoles2NYBT and ReachOK2QYT appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireSurjIso

/-!
# Native Query/Phase Simulation Infrastructure for `FsSlice` (`Session/FsSimBase`, SC2)

**Not trusted.** Discharges the code-level simulation building blocks for `fsCompileCodeInst`
(`Session/FsCodeDefs`):

1. **Tight `65 * |layEnc| + flatDesConst` deserializer cost (`§1`)**:
   * `flatDesConst`, `sLayPt_flat_cost`, `sLayPt_desFOKN_flat`, `phaseDesCode_desOK_flat`, and
     `phaseDesAssoc6Code_desOK_flat`: tighter than generic `ndesTD` (`75 * n`) so `66 * cap + 2 ^ 16`
     in `FsCodeDefs` and `< 280 * n` phase `tD` budgets (`fsPubTD`, `fsOtherTD`) hold at all `w ≥ 64`.
2. **Unconditional `SerFOK` for `wireOtccaChalSerCode` (`§2`)**:
   * `wireBytesVec66NSer` and `wireOtccaChalSerCode_serFOK`: proves `wireOtccaChalSerCode` emits
     the exact `BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x))` bit string on
     `(sessPrimSpec ℓ Pt + WireG ℓ)` within `48 * qLen + 2 ^ 15` steps for all `x`.
3. **Closed `QueryCodeOKOn` / `QueryCodeOKAt` and `RedGenOK1 35` / `RedGenOK 35` (`§3`)**:
   * Concrete `AnsPred`s (`fsPubPadA`, `fsSlotPadA`, `fsSaltPadA`, `fsWirePadA`, `fsCoinPadA`),
     `valFitsW_of_fs*PadA`, and closed `RedGenOK1 35` / `RedGenOK 35` across all 9 fields of
     `fsCompileCodeInst` under `64 ≤ w ≤ 192`, `LawfulBitCodec Pt`, and
     `∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt`.
4. **Bit-exact 2-stage phase codecs & `NatCodecHoles2RBT.toRYBT` (`§4`)**:
   * `desSerOKG_cdN`, `desSerOKG_resN`, `desSerOKG_fin2N`, `desSerOKG_preN`, and
     `NatCodecHoles2RBT.toRYBT` assembling `FsSimW.RedHoles2NYBT` for `nativeRC2` with per-phase
     `CodecCode`s `ccI ccP ccC ccR ccO ccF` and pause-query-indexed `InvP t`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG fsQ)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot TransducerWireSpec TwoStageWireSpec packBits wordBits
  wordsFor writeWords)
open ReductionDsl (AtomicSort B BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface
  OTCCATag Ops PlainT Sig TwoStageCostedReduction Ty U64 atomicFsOps atomicPureOps atomicSig
  derivedMsgKeysT fitBytesN fsRecvStOfV fsRecvStT fsRrDec fsSendStOfV fsSendStT fsaeadPubCodec
  fsaeadPubTargetIface fsaeadRatchetCodec lctOfV saltPrfTargetIface slotOtccaCodec
  slotOtccaTargetIface wireSaltCtOfV wireOtccaTargetIface wireSignalHdrOfV wireSignalHdrT)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl RestQ SampQTbl TEmbed WireBij)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb coinWireBij fsCov padCoinIface padIface
  padPrimBij padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFOK.toDesOK DesFPre SerFOK SerFPost
  desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono QueryCodeOKOn
  queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode cdLoadCode_exec cdLoadCode_safe
  desSerOKG_of_V desSerOK_haltV finGlue finGlue_exec finGlue_safe preLoadCode preLoadCode_exec
  preLoadCode_safe resGlue resGlue_exec resGlue_safe upd2_apply upd3_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCodeOK asmExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (loopBase_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_OK atomicSignalMsgParseTbl_covers_signalMsgParse)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred BlobAt EnvFitsW FrameDiscipline
  FrameRepr Repr ValFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk lenGuardOK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn2_inlRed2 redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree QFree.append det_ite_false
  det_ite_true det_loop det_of det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navFrom navFrom_append
  navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit qfree_navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPost DesPre Hmax InOK InvN LayoutOK
  Repr_valFitsW desStore_facts desStore_spec det_post finLoadCode finLoadCode_exec
  finLoadCode_safe loadCfg pairLoadCode pairLoadCode_exec pairLoadCode_safe
  ramLoad_eq regC regLen regOut regSt regT regX serPreCode serPreCode_exec stStoreCode
  stStoreCode_safe writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer Repr_update
  Safe SafeAll exec execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time TailPost TailPre envHead
  envHead_cons framePre_head guardRun_queryThen mem_gsupp_query qSeg1 qSeg1_exec qSeg1_length
  qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ runIn_none_of_block
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N queryPrimOKN queryTailN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKGAt JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Common renaming det_seq → det_seq_block
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsPubG_domain
  lawful_primAdd_domain lawful_saltPrfG_domain lawful_sessPrimDomain lawful_sessPrimQuery
  lawful_slotG_domain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_zero_iff)
open Computational.Proofs.WordRAM.Native.BitsWr (WrInv fits_of_le_w lenR_ne
  loopC_parts rdBitN_data rdBitN_safe wordsFor_lt wrBit_det wrInv_init wrPost_of_inv)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit putBit_length rdBit rdBit_length)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod ndesOpt ndesOptAlloc ndesOptTime
  ndesProd ndesSum ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (ndes_desFOKN)
open Computational.Proofs.WordRAM.Native.DesI (NScratch ndesBase ndesBool ndesNat ndesUnit)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost rdNatT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN det_after_navSer
  nserPre_after_post nserPrefixed nwSerCode nwSerCode_length nwSer_serFOK nwSer_serFOK_of
  qfree_wrConstSeq serKeepN_regFp_regQ wrConstSeq wrConstSeq_length wrPost_trans wrPre_goto
  wrPre_mono)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (addOracleSigma_encode_split adm_noTbl
  fsaeadPubCod_adm saltPrfCod_adm sessCodIn sessCodLay sessCodLay_layEnc sessCodTy
  sessPrimAdd_encode_inl sessPrimAdd_encode_inr singleOracleSigma_encode_split slotOtccaCod_adm
  sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_opt_map_layEnc
  sLay_wireSaltCt_layEnc sLay_wireSignalHdr_layEnc wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK
  sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_bits flatSer_time_le
  flatTimeConst fsaeadPubChalSer fsaeadPubChalSer_bits_inr layNoNatTag lawful_wireBij_domCodec
  ptEncDomSer regQ_ge13 saltPrfChalSer saltPrfChalSer_bits_inr sEnc_eq_aEnc sessDomSer
  sessDomSer_bits_add sessDomSer_bits_coin slotOtccaChalSer slotOtccaChalSer_bits_inr symOpDomSer
  tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat clampNat_eq_self
  layEnc_clampNat_length_le natLeavesLt_clampNat queryPrimOKN_clamp sLayPtDesCodeCap
  sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits queryPrimOKN_atTag)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsCovCoin fsLiftRest1 fsLiftRest2
  fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob copyBitsFromBlob_length
  fin2PCN fsCoinQC fsCompileCodeInst fsCovPrimCode fsPrimAnsCap fsPubAnsCap fsSlotAnsCap
  fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC slotOtccaQC wireByte66Step
  wireByte66Step_length wireBytesVec66SerCode wireBytesVec66SerCode_length wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt PrimOKC.toOn
  PrimOKCOn PrimOKCOn.mono_time QueryCodeOKAt asmCompileComp_okOn_at
  compileExpr_sumInl_okOn fsAdvSampCode fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_ok35
  fsEMF fsEMF0 fsOpB fsOpB0 fsPureMFTbl_extOKOn lSaltRedR_ops lWireAd66 lWireAd66_decode_encode
  lWireRedR_ops0 lWireRedR_safeAt multiRedAuthR_ops multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops
  pubRedR_ops queryPrimOKN_on slotSaltRedR_ops slotWireRedR_ops sumInl_gen2_of_asmOn_ops
  sumInl_gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assocSumCode assocSumCode_length
  assocSumVal assoc6Val desFOK_assocSum phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode
  phaseDesLen sumL6 sumR6)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinBijR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR
  saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT RedHoles2NYBT)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij saltPrfWireBij
  slotOtccaWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP desSerOKG_handleN desSerOK_initN
  handlePCN initPCN serHaltNat_spec)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)

namespace Computational.Proofs.WordRAM.Session.FsSimBase

/-! ## 1. Tight `65 * |layEnc| + flatDesConst` deserializer cost & `DesFOKN` / `DesOK` -/

/-- Structural constant additive overhead of `ndes` (`alloc + time`) on a `tyFlat` type. -/
@[expose] def flatDesConst {S : Sig} : Ty S → Nat
  | .unit => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 82
  | .opt t => 35 + flatDesConst t
  | .prod t u => 12 + flatDesConst t + flatDesConst u
  | .sum t u => 38 + max (flatDesConst t) (flatDesConst u)
  | .list _ => 0
  | .tbl _ => 0

private theorem aFramePt_size_le_one {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (b : AtomicSort) :
    Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size ((aFramePt ℓ Pt b).getD (.fixed 0)) ≤
      1 := by
  cases b <;> simp [aFramePt, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]

/-- **Tight `65 * |layEnc| + flatDesConst` bound** on `ndes` `alloc + time` for any `tyFlat`
`atomicSig ℓ Pt` type `t`. -/
theorem sLayPt_flat_cost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyFlat t = true →
      ∀ v : t.denote,
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).alloc v +
          (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).time v ≤
          65 * (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length + flatDesConst t
  | .unit, _, _, () => by
      simp [sLayPt, ndes, ndesUnit, layEnc, flatDesConst]
  | .bool, _, _, _ => by
      simp [sLayPt, ndes, ndesBool, layEnc, flatDesConst]
  | .nat, _, _, _ => by
      simp [sLayPt, ndes, ndesNat, rdNatT, layEnc, flatDesConst]
      omega
  | .base b, _, _, v => by
      have hwf := wordsFor_le_self w (aEnc ℓ Pt b v).length
      have hsz := aFramePt_size_le_one (ℓ := ℓ) (Pt := Pt) b
      simp only [sLayPt, ndes, ndesBase, layEnc, flatDesConst]
      omega
  | .opt _, _, _, none => by
      simp [sLayPt, ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layEnc, flatDesConst]
      omega
  | .opt t, h, hf, some a => by
      have ih := sLayPt_flat_cost hw t h hf a
      simp only [sLayPt, ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layEnc,
        List.length_cons, flatDesConst]
      omega
  | .prod t u, h, hf, (a, b) => by
      obtain ⟨hft, hfu⟩ := Bool.and_eq_true_iff.1 hf
      have iht := sLayPt_flat_cost hw t h.1 hft a
      have ihu := sLayPt_flat_cost hw u h.2 hfu b
      simp only [sLayPt, ndes, ndesProd, layEnc, List.length_append, flatDesConst]
      omega
  | .sum t u, h, hf, .inl a => by
      obtain ⟨hft, _⟩ := Bool.and_eq_true_iff.1 hf
      have iht := sLayPt_flat_cost hw t h.1 hft a
      have hle : flatDesConst t ≤ max (flatDesConst t) (flatDesConst u) := Nat.le_max_left _ _
      simp only [sLayPt, ndes, ndesSum, ndesSumAlloc, ndesSumTime,
        layEnc, List.length_cons, flatDesConst]
      omega
  | .sum t u, h, hf, .inr b => by
      obtain ⟨_, hfu⟩ := Bool.and_eq_true_iff.1 hf
      have ihu := sLayPt_flat_cost hw u h.2 hfu b
      have hle : flatDesConst u ≤ max (flatDesConst t) (flatDesConst u) := Nat.le_max_right _ _
      simp only [sLayPt, ndes, ndesSum, ndesSumAlloc, ndesSumTime,
        layEnc, List.length_cons, flatDesConst]
      omega
  | .list _, _, hf, _ | .tbl _, _, hf, _ => Bool.noConfusion hf

private theorem keep_fp_st_ok (i : Fin numRegs) (hi : i = regFp ∨ i = regSt) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rcases hi with rfl | rfl <;> decide

/-- **`DesFOKN` for `sLayPtDesCode` on any `adm` + `tyFlat` type with custom `tD`**, requiring only
`66 * |bs| + flatDesConst t + w + 16 ≤ tD |bs|`! -/
theorem sLayPt_desFOKN_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hf : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (Keep : Fin numRegs → Prop)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ regX)
    (tD : ℕ → ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      66 * bs.length + flatDesConst t + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX Keep t tD In := by
  refine ndes_desFOKN (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o
    hb regC regQ regT regX Keep tD In nwRegs_regC_regQ regX_ne_regHp hKeep ?_ hc
  intro bs v hv
  obtain ⟨hbs, hvf, hbd⟩ := hIn bs v hv
  have hcost := sLayPt_flat_cost hw t (adm_noTbl t ha) hf v
  rw [← hbs] at hcost
  exact ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf, by omega⟩

private theorem desFOK_of_desFOKN_zero' {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lD hb : Nat} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (h0 : BlockAt p o [.const regQ 0])
    (hN : DesFOKN (spec := spec) w M enc p (o + 1) lD hb regC regQ regT regX
      (fun i => i = regFp ∨ i = regSt) t tD In) :
    DesFOK (spec := spec) w M enc p o (1 + lD) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) t (fun n => 1 + tD n) In := by
  intro bs v hv
  have hZ := block_mono (straight_spec (spec := spec) w M p [.const regQ 0] o h0)
    (Pre' := DesFPre w hb regC regT (1 + tD bs.length) bs)
    (fun _ _ _ => ⟨fits_of_le_w (Nat.zero_le w), trivial⟩)
    (fun _ _ _ _ _ h => h) le_rfl
  obtain ⟨gN, hgN⟩ := hN [] bs v hv
  have hSeq := det_seq_block hZ hgN (by
    rintro c - ⟨hT, hW, hpk, h0b, hhb, hF⟩ - -
    have he_Q : (execs [RAMInstr.const regQ 0] c).data.regs regQ = ([] : List Bool).length := rfl
    have he_T : (execs [RAMInstr.const regQ 0] c).data.regs regT = c.data.regs regT := rfl
    have he_C : (execs [RAMInstr.const regQ 0] c).data.regs regC = c.data.regs regC := rfl
    have he_hp : (execs [RAMInstr.const regQ 0] c).data.regs regHp = c.data.regs regHp := rfl
    have he_mem : (execs [RAMInstr.const regQ 0] c).data.mem = c.data.mem := rfl
    refine ⟨he_Q, ?_, ?_, ?_, h0b, ?_, ?_⟩
    · rw [he_T]; exact hT
    · rw [he_mem, he_C]; exact hW
    · rw [he_C, he_hp]; exact hpk
    · rw [he_hp]; exact hhb
    · rw [he_hp]; exact fits_mono hF (by omega))
  refine ⟨_, block_mono hSeq (fun _ _ hP => hP) ?_ le_rfl⟩
  rintro c _ _ _ _ ⟨_, rfl, hR, hle, hle', hb0, hq, hK⟩
  have he_hp : (execs [RAMInstr.const regQ 0] c).data.regs regHp = c.data.regs regHp := rfl
  have he_mem : (execs [RAMInstr.const regQ 0] c).data.mem = c.data.mem := rfl
  have he_q : (execs [RAMInstr.const regQ 0] c).queries = c.queries := rfl
  rw [he_hp] at hle hle'
  rw [he_q] at hq
  refine ⟨hR, hle, by dsimp only at hle' ⊢; omega,
    fun a ha => by rw [hb0 a (by rw [he_hp]; exact ha), he_mem], hq, fun i hi => ?_⟩
  rw [hK i hi]
  rcases hi with rfl | rfl <;> rfl

/-- **Tight `66 * |bs|` `Phase.DesOK` for `phaseDesCode`** on any `adm` + `tyFlat` type `t`. -/
theorem phaseDesCode_desOK_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hf : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      1 + (66 * bs.length + flatDesConst t + w + 16) ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb (3 + T) t
      In := by
  have hdlen : desPrologue.length = 3 := rfl
  have hclen : ([RAMInstr.const regQ 0]).length = 1 := rfl
  obtain ⟨hpro, hrest⟩ := blockAt_app hc hdlen
  obtain ⟨h0, hdes⟩ := blockAt_app hrest hclen
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  let tD : ℕ → ℕ := fun n => 66 * n + flatDesConst t + w + 16
  have hFN := sLayPt_desFOKN_flat (spec := spec) hw hPt t ha hf M p (o + 4) hb
    (fun i => i = regFp ∨ i = regSt) keep_fp_st_ok tD
    (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v)
    (fun _ _ ⟨h1, h2⟩ => ⟨h1, h2, le_rfl⟩) hdes
  have hF0 := desFOK_of_desFOKN_zero' (spec := spec) h0 hFN
  have hF : DesFOK (spec := spec) w M (aEnc ℓ Pt) p (o + 3)
      (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) t (fun n => 1 + tD n) In :=
    fun bs v hv => hF0 bs v ⟨(hIn bs v hv).1, (hIn bs v hv).2.1⟩
  have hOut := DesFOK.toDesOK (spec := spec) hpro hF (Or.inr rfl)
    (fun bs v hv => (hIn bs v hv).2.2)
  have heqL : 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
      phaseDesLen w hw t (adm_noTbl t ha) := by
    simp [phaseDesLen]; omega
  rwa [heqL] at hOut

private theorem assoc6Val_eq' {α0 α1 α2 α3 α4 α5 : Type}
    (x : (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5)) :
    assocSumVal (assocSumVal (assocSumVal (assocSumVal x))) = assoc6Val x := by
  rcases x with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rfl

private theorem desFOK_assocSum_step {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len o' len' hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (ho' : o + len = o') (hlen' : len + 26 = len')
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum (.sum A B) C) tD In)
    (hc : BlockAt p o' (assocSumCode o'))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o len' hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  subst ho'; subst hlen'
  exact desFOK_assocSum hw hD hc hIn

/-- **Tight `66 * |bs|` `Phase.DesOK` for `phaseDesAssoc6Code`** on any `adm` + `tyFlat` 6-way sum
(`fsaeadPubCodec.Q`, `fsaeadRatchetCodec.Q`), enabling `< 160 * n` / `< 280 * n` phase `tD`! -/
theorem phaseDesAssoc6Code_desOK_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    (hf : tyFlat (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : ℕ) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      1 + (66 * bs.length + flatDesConst (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) + w + 16) + 104 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha)) hb (3 + T)
      (sumR6 Q0 Q1 Q2 Q3 Q4 Q5) In := by
  let TL := sumL6 Q0 Q1 Q2 Q3 Q4 Q5
  let hL := adm_noTbl TL ha
  let lD := sLayPtDesLen w hw TL hL
  have hdlen : desPrologue.length = 3 := rfl
  have hclen : ([RAMInstr.const regQ 0]).length = 1 := rfl
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc hdlen
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 hclen
  rw [show o + 3 + 1 = o + 4 by omega] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw TL hL (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  let tD : ℕ → ℕ := fun n => 66 * n + flatDesConst TL + w + 16
  let In0 : List Bool → TL.denote → Prop := fun bs vL =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt TL hL) vL ∧ ValFitsW w (aEnc ℓ Pt) TL vL
  have hFN := sLayPt_desFOKN_flat (spec := spec) hw hPt TL ha hf M p (o + 4) hb
    (fun i => i = regFp ∨ i = regSt) keep_fp_st_ok tD In0
    (fun _ _ ⟨h1, h2⟩ => ⟨h1, h2, le_rfl⟩) hdes
  have hF0 := desFOK_of_desFOKN_zero' (spec := spec) h0 hFN
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOK_assocSum_step (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOK_assocSum_step (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOK_assocSum_step (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3
    (fun _ _ h => h)
  have hF4 := desFOK_assocSum_step (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by omega) (by omega) hF3 ha4
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (assocSumVal vL)),
        ⟨assocSumVal (assocSumVal vL), ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [assoc6Val_eq', hEq])
  have hOut := DesFOK.toDesOK (spec := spec) hpro hF4 (Or.inr rfl) (fun bs vR hvR => by
    obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
    dsimp only [tD, TL] at hT ⊢
    omega)
  have heqL : 3 + (1 + lD + 104) = phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 hL := by
    simp [phaseDesAssoc6Len, lD, TL]; omega
  rwa [heqL] at hOut

/-! ## 2. Unconditional `NSerI` & `SerFOK` for `wireOtccaChalSerCode` (`fitBytesN 66`) -/

section WireSer66

private theorem encode_list_cons {α : Type} [BitCodec α] (b : α) (tl : List α) :
    BitCodec.encode (b :: tl) = true :: (BitCodec.encode b ++ BitCodec.encode tl) := by
  simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList]

private theorem list_bv8_encode_length (ad : List (BitVec 8)) :
    (BitCodec.encode ad).length = 9 * ad.length + 1 := by
  induction ad with
  | nil => rfl
  | cons b tl ih =>
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      rw [encode_list_cons, List.length_cons, List.length_append, hb, ih]
      simp only [List.length_cons]
      omega

private theorem list_bv8_encode_slice? :
    ∀ (ad : List (BitVec 8)) (j : ℕ) (_hj : j < ad.length) (t : ℕ) (_ht : t < 8),
      (BitCodec.encode ad)[9 * j + 1 + t]? = (BitCodec.encode ad[j])[t]?
  | [], _, hj, _, _ => nomatch hj
  | b :: tl, 0, _, t, ht => by
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      rw [encode_list_cons, show 9 * 0 + 1 + t = t + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)]
      rfl
  | b :: tl, j + 1, hj, t, ht => by
      have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      have hj' : j < tl.length := by simp at hj; omega
      rw [encode_list_cons, show 9 * (j + 1) + 1 + t = (8 + (9 * j + 1 + t)) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
      simp only [hb, Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact list_bv8_encode_slice? tl j hj' t ht

private theorem list_bv8_encode_slice (ad : List (BitVec 8)) (j : ℕ) (hj : j < ad.length)
    (t : ℕ) (ht : t < 8) :
    (BitCodec.encode ad)[9 * j + 1 + t]'(by rw [list_bv8_encode_length]; omega) =
      (BitCodec.encode ad[j])[t]'(by rw [encode_bitVec_length]; exact ht) := by
  have h := list_bv8_encode_slice? ad j hj t ht
  rw [List.getElem?_eq_getElem (by rw [list_bv8_encode_length]; omega),
      List.getElem?_eq_getElem (by rw [encode_bitVec_length]; exact ht)] at h
  exact Option.some.inj h

private theorem encode_bv8_zero : BitCodec.encode (0#8 : BitVec 8) = List.replicate 8 false := by
  decide

private def fit66Chunk (ad : List (BitVec 8)) (j : ℕ) : List Bool :=
  if h : j < ad.length then BitCodec.encode ad[j] else List.replicate 8 false

private theorem fit66Chunk_length (ad : List (BitVec 8)) (j : ℕ) :
    (fit66Chunk ad j).length = 8 := by
  unfold fit66Chunk
  split_ifs with h
  · exact encode_bitVec_length ad[j]
  · simp

private theorem fit66Prefix_eq_flatMap (ad : List (BitVec 8)) :
    ∀ j ≤ 66,
      ((List.range j).flatMap (fit66Chunk ad)) =
        (((ad ++ List.replicate 66 0#8).take j).flatMap BitCodec.encode)
  | 0, _ => rfl
  | j + 1, hj => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        fit66Prefix_eq_flatMap ad j (by omega)]
      have hlen : j < (ad ++ List.replicate 66 0#8).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton]
      congr 1
      unfold fit66Chunk
      split_ifs with hja
      · rw [List.getElem_append_left hja]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate, encode_bv8_zero]

private theorem fit66Prefix_66_eq_encode (ad : List (BitVec 8)) :
    ((List.range 66).flatMap (fit66Chunk ad)) = BitCodec.encode (fitBytesN 66 ad) :=
  fit66Prefix_eq_flatMap ad 66 le_rfl

private theorem fit66Prefix_length (ad : List (BitVec 8)) :
    ∀ j, ((List.range j).flatMap (fit66Chunk ad)).length = 8 * j
  | 0 => rfl
  | j + 1 => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        fit66Prefix_length ad j, fit66Chunk_length]
      omega

theorem qfree_copyBitsFromBlob (lenR : Fin numRegs) :
    ∀ (k o : ℕ), QFree (copyBitsFromBlob lenR k o)
  | 0, _ => qfree_lit rfl
  | k + 1, o =>
      (qfree_lit rfl).append ((qfree_lit rfl).append (qfree_copyBitsFromBlob lenR k (o + 19)))

theorem qfree_wireByte66Step (lenR : Fin numRegs) (o : ℕ) :
    QFree (wireByte66Step lenR o) := by
  unfold wireByte66Step
  refine (qfree_lit rfl).append ?_
  refine (qfree_iteC _ _ _ _ (fun oE => qfree_wrConstSeq lenR _ oE)
    (fun oT => QFree.cons rfl (qfree_copyBitsFromBlob lenR 8 (oT + 1)))).append ?_
  exact qfree_lit rfl

theorem qfree_wireBytesVec66 (π : List Bool) (lenR : Fin numRegs) (o : ℕ) :
    QFree (wireBytesVec66SerCode π lenR o) := by
  unfold wireBytesVec66SerCode loopC
  refine (qfree_navCode π).append ((qfree_lit rfl).append ?_)
  exact QFree.cons rfl ((qfree_wireByte66Step lenR _).append (qfree_lit rfl))

private theorem blob_len'
    {w : ℕ} {lenR : Fin numRegs} {m0 : ℕ → ℕ} {r0 : Fin numRegs → ℕ}
    {acc bs new : List Bool} {hb hp x k : ℕ} {c : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hW : WrInv w lenR m0 r0 acc new k c)
    (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC)
    (hFx : Fits w x) (hN : c.data.regs rN = x + 1) :
    SafeAll w blobLen c ∧ WrInv w lenR m0 r0 acc new k (execs blobLen c) ∧
    (execs blobLen c).data.regs rD = bs.length ∧
    ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
  have hBl3 := hBl.2.2.1
  have hx : c.data.mem x = bs.length := by
    rw [hW.mem, writeWords_below _ _ _ (by omega)]
    exact hBl.1
  have hr : ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
    intro i hi; simp [blobLen, exec, hi]
  refine ⟨?_, hW.congr h13 (by simp [blobLen, exec]) (fun i _ _ _ h4 _ _ => hr i h4), ?_, hr⟩
  · simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hN, hW.pre.one, Nat.add_sub_cancel, and_true]
    exact hFx
  · simp [blobLen, exec, RAMBinOp.eval, hN, hW.pre.one, hx]

/-- Unrolled `copyBitsFromBlob lenR n` with a single `sb`-independent transition function `gN`. -/
private theorem copyBitsFromBlob_det_uniform {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (hb hp x : Nat) (bs : List Bool)
    (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC) (hF : Fits w (x + 595))
    (acc : List Bool) :
    ∀ (n oS : ℕ), BlockAt p oS (copyBitsFromBlob lenR n oS) →
      ∃ gN, ∀ (sb : ℕ) (_hsb : sb + n ≤ bs.length) (_hsb594 : sb + n ≤ 594) (chunk : List Bool)
        (_hcL : chunk.length = n)
        (_hch : ∀ t (ht : t < n), bs[sb + t]'(by omega) = chunk[t]'(by omega))
        (new : List Bool) (rem iVal : ℕ),
        DetB (spec := spec) w M p oS (19 * n)
          (fun c => WrInv w lenR m0 r0 acc new (n + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          gN
          (fun _ c' => WrInv w lenR m0 r0 acc (new ++ chunk) rem c' ∧
            c'.data.regs rN = x + 1 ∧ c'.data.regs rSB = sb + n ∧ c'.data.regs rI = iVal)
          (19 * n)
  | 0, oS, hb0 => by
      refine ⟨id, fun sb _ _ chunk hcL _ new rem iVal => ?_⟩
      rcases chunk with _ | ⟨_, _⟩
      · have h0 := (DetB.len_eq
          (det_straight (spec := spec) (w := w) (M := M) (p := p) [] oS hb0)
          (rfl : ([] : List (RAMInstr numRegs)).length = 0)).mono'
          (Pre' := fun c => WrInv w lenR m0 r0 acc new rem c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          (Q' := fun c c' => c' = c) (t' := 0)
          (fun _ _ => trivial) (fun _ _ _ _ => rfl) le_rfl
        exact h0.mono' (fun _ h => by simpa using h)
          (fun _ _ ⟨hW, hN, hSB, hI⟩ rfl => by
            simp only [execs] at *
            exact ⟨by simpa using hW, hN, by omega, hI⟩) le_rfl
      · exact nomatch hcL
  | m + 1, oS, hbS => by
      have hbS' : BlockAt p oS ((rdBit rN rSB ++ putBit rC lenR false (oS + 8)) ++
          copyBitsFromBlob lenR m (oS + 19)) := by
        simpa [copyBitsFromBlob, List.append_assoc] using hbS
      obtain ⟨hb1, hbRest⟩ := blockAt_app hbS'
        (by simp [rdBit_length, putBit_length] :
          (rdBit rN rSB ++ putBit rC lenR false (oS + 8)).length = 19)
      obtain ⟨hbRd, hbPut⟩ := blockAt_app hb1 (rdBit_length rN rSB)
      obtain ⟨gP, hP⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (oS + 8) hbPut
      have hP' := DetB.len_eq hP (by simp [putBit_length] : _ = 11)
      have hR0 := DetB.len_eq
        (det_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) oS hbRd)
        (rfl : (rdBit rN rSB).length = 8)
      obtain ⟨gM, hgM⟩ := copyBitsFromBlob_det_uniform (spec := spec) (M := M) hw lenR h13 m0 r0
        hb hp x bs hBl hpC hF acc m (oS + 19) hbRest
      refine ⟨fun c => gM (gP (execs (rdBit rN rSB) c)),
        fun sb hsb hsb600 chunk hcL hch new rem iVal => ?_⟩
      rcases chunk with _ | ⟨b0, tl⟩
      · exact nomatch hcL
      · have htlL : tl.length = m := by simp at hcL; omega
        have hsb0 : sb < bs.length := by omega
        have hb0_eq : bs[sb]'hsb0 = b0 := by simpa using hch 0 (by omega)
        have hRdF : ∀ c, WrInv w lenR m0 r0 acc new (m + 1 + rem) c →
            c.data.regs rN = x + 1 → c.data.regs rSB = sb → c.data.regs rI = iVal →
            SafeAll w (rdBit rN rSB) c ∧
            WrInv w lenR m0 r0 acc new ((m + rem) + 1) (execs (rdBit rN rSB) c) ∧
            (execs (rdBit rN rSB) c).data.regs rT = (if b0 then 1 else 0) ∧
            (execs (rdBit rN rSB) c).data.regs rN = x + 1 ∧
            (execs (rdBit rN rSB) c).data.regs rSB = sb + 1 ∧
            (execs (rdBit rN rSB) c).data.regs rI = iVal := by
          intro c hW hN hSB hI
          obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
          have hbits := (bitsAt_zero_iff hw m0 (x + 1) bs).mpr hBl.2.2.2
          have e1 := hbits sb hsb0
          simp only [Nat.zero_add] at e1
          have hlt := wordsFor_lt hw hsb0
          have hBl3 := hBl.2.2.1
          have hmem : c.data.mem (x + 1 + sb / w) = m0 (x + 1 + sb / w) := by
            rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
          have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit
              (c.data.regs rSB % w) = b0 := by
            rw [hN, hSB, hmem, e1, hb0_eq]
          exact ⟨rdBitN_safe c hw hW.pre.one hW.pre.wr
              (by rw [hN, hSB]; exact fits_mono hF (by omega)),
            (hW.congr h13 hM (fun i a b1 _ _ _ d => hR i a b1 d)).mono (by omega),
            by rw [hT, e2],
            by rw [hR rN (by decide) (by decide) (by decide), hN],
            by rw [hSB', hSB],
            by rw [hR rI (by decide) (by decide) (by decide), hI]⟩
        have h1 := hR0.mono'
          (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sb ∧ c.data.regs rI = iVal)
          (Q' := fun c c' => c' = execs (rdBit rN rSB) c) (t' := 8)
          (fun c ⟨hW, hN, hSB, hI⟩ => (hRdF c hW hN hSB hI).1)
          (fun _ _ _ _ => rfl) (by rfl)
        have h12 := det_seq h1 hP' (fun c _ ⟨hW, hN, hSB, hI⟩ rfl => by
          obtain ⟨-, hW1, hT1, -⟩ := hRdF c hW hN hSB hI
          exact ⟨m0, r0, acc, new, m + rem, b0, hW1, hT1⟩)
        have hdM := hgM (sb + 1) (by omega) (by omega) tl htlL
          (fun t ht => by
            have := hch (t + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this)
          (new ++ [b0]) rem iVal
        have hdAll := det_seq (DetB.len_eq h12 (by omega : 8 + 11 = 19)) hdM
          (fun c _ ⟨hW, hN, hSB, hI⟩ ⟨rfl, hq2⟩ => by
            obtain ⟨-, hW1, hT1, hN1, hSB1, hI1⟩ := hRdF c hW hN hSB hI
            obtain ⟨hW2, hR2⟩ := hq2 m0 r0 acc new (m + rem) b0 hW1 hT1
            exact ⟨hW2,
              (hR2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN1,
              (hR2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hSB1,
              (hR2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI1⟩)
        refine DetB.len_eq (hdAll.mono' (fun _ h => h)
          (fun _ _ _ ⟨_, hWM, hNM, hSBM, hIM⟩ => ?_) (by omega)) (by omega)
        exact ⟨hWM.new_eq (by simp [List.append_assoc]), hNM, by omega, hIM⟩

/-- Loop invariant for `wireBytesVec66SerCode` at `k` remaining bytes (`j = 66 - k`). -/
private def Wire66Inv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc : List Bool) (ad : List (BitVec 8)) (x k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := 66 - k
  k ≤ 66 ∧
  c.data.regs rI = k ∧
  c.data.regs rN = x + 1 ∧
  c.data.regs rSB = 9 * min j ad.length ∧
  WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 * k) c

private theorem wireByte66Step_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc : List Bool) (ad : List (BitVec 8)) (hb hp x o : Nat)
    (hBl : BlobAt w m0 hb hp x (BitCodec.encode ad)) (hpC : hp ≤ r0 rC)
    (hF : Fits w (x + 595))
    (hbk : BlockAt p o (wireByte66Step lenR o)) :
    ∃ gB, ∀ k, DetB (spec := spec) w M p o (wireByte66Step lenR o).length
      (Wire66Inv w lenR m0 r0 acc ad x (k + 1)) gB
      (fun _ c' => Wire66Inv w lenR m0 r0 acc ad x k c') 200 := by
  have h0 : BlockAt p o ((blobLen ++ [.bin .add rX rSB rONE]) ++
      (iteC (.lt rX rD) (o + 3)
        (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
        (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1)) ++
       [.bin .sub rI rI rONE])) := by
    simpa [wireByte66Step, List.append_assoc] using hbk
  have hHeadLen : (blobLen ++ [RAMInstr.bin .add rX rSB rONE]).length = 3 := rfl
  obtain ⟨hHead, hRest1⟩ := blockAt_app h0 hHeadLen
  have hBlLen : blobLen.length = 2 := rfl
  obtain ⟨hBlB, hAddX⟩ := blockAt_app hHead hBlLen
  have hIteLen : (iteC (.lt rX rD) (o + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1))).length = 251 := by
    simp [iteC, wrConstSeq_length, copyBitsFromBlob_length]
  obtain ⟨hIte, hSubI⟩ := blockAt_app hRest1 hIteLen
  obtain ⟨hbr, hjmp, hElse, hThen⟩ := iteC_parts (p := p) hIte
  have hELen : (wrConstSeq lenR (List.replicate 8 false) (o + 3 + 1)).length = 96 := by
    simp [wrConstSeq_length]
  rw [hELen] at hbr hjmp hThen
  have hTLen : (RAMInstr.bin .add rSB rSB rONE ::
      copyBitsFromBlob lenR 8 (o + 3 + 96 + 2 + 1)).length = 153 := by
    simp [copyBitsFromBlob_length]
  rw [hTLen] at hjmp
  have hAddSBLen : ([RAMInstr.bin .add rSB rSB rONE]).length = 1 := rfl
  obtain ⟨hAddSB, hCopy8⟩ := blockAt_app
    (show BlockAt p (o + 3 + 96 + 2) ([RAMInstr.bin .add rSB rSB rONE] ++
      copyBitsFromBlob lenR 8 (o + 3 + 96 + 2 + 1)) from hThen)
    hAddSBLen
  obtain ⟨gC, hgC⟩ := copyBitsFromBlob_det_uniform (spec := spec) (M := M) hw lenR h13 m0 r0 hb
    hp x (BitCodec.encode ad) hBl hpC hF acc 8 (o + 3 + 96 + 2 + 1) hCopy8
  have zeroLoop : ∀ (n oZ : ℕ), BlockAt p oZ (wrConstSeq lenR (List.replicate n false) oZ) →
      ∃ gZ, ∀ (new : List Bool) (rem iVal sbVal : ℕ),
        DetB (spec := spec) w M p oZ (12 * n)
          (fun c => WrInv w lenR m0 r0 acc new (n + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
          gZ
          (fun _ c' => WrInv w lenR m0 r0 acc (new ++ List.replicate n false) rem c' ∧
            c'.data.regs rN = x + 1 ∧ c'.data.regs rSB = sbVal ∧ c'.data.regs rI = iVal)
          (12 * n) := by
    intro n
    induction n with
    | zero =>
        intro oZ hb0
        refine ⟨id, fun new rem iVal sbVal => ?_⟩
        have h0' := (DetB.len_eq
          (det_straight (spec := spec) (w := w) (M := M) (p := p) [] oZ hb0)
          (rfl : ([] : List (RAMInstr numRegs)).length = 0)).mono'
          (Pre' := fun c => WrInv w lenR m0 r0 acc new rem c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
          (Q' := fun c c' => c' = c) (t' := 0)
          (fun _ _ => trivial) (fun _ _ _ _ => rfl) le_rfl
        exact h0'.mono' (fun _ h => by simpa using h)
          (fun _ _ ⟨hW, hN, hSB, hI⟩ rfl => ⟨by simpa using hW, hN, hSB, hI⟩) le_rfl
    | succ m ih =>
        intro oZ hbZ
        have hbZ' : BlockAt p oZ (([RAMInstr.copy rT rZ] ++ putBit rC lenR false (oZ + 1)) ++
            wrConstSeq lenR (List.replicate m false) (oZ + 12)) := by
          dsimp only [List.replicate, wrConstSeq, Computational.Proofs.WordRAM.Native.Code.wrConst]
            at hbZ
          simpa only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            List.append_assoc] using hbZ
        have hb1Len : ([RAMInstr.copy rT rZ] ++ putBit rC lenR false (oZ + 1)).length = 12 := by
          simp [putBit_length]
        obtain ⟨hb1, hbRest⟩ := blockAt_app hbZ' hb1Len
        have hbCpLen : ([RAMInstr.copy rT rZ]).length = 1 := rfl
        obtain ⟨hbCp, hbPut⟩ := blockAt_app hb1 hbCpLen
        obtain ⟨gP, hP⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (oZ + 1)
          hbPut
        have hP' := DetB.len_eq hP (by simp [putBit_length] : _ = 11)
        have hCp := DetB.len_eq
          (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rT rZ] oZ hbCp)
          (rfl : ([RAMInstr.copy rT rZ]).length = 1)
        obtain ⟨gM, hgM⟩ := ih (oZ + 12) hbRest
        refine ⟨fun c => gM (gP (execs [RAMInstr.copy rT rZ] c)), fun new rem iVal sbVal => ?_⟩
        have h1 := hCp.mono'
          (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧
            c.data.regs rN = x + 1 ∧ c.data.regs rSB = sbVal ∧ c.data.regs rI = iVal)
          (Q' := fun c c' => c' = execs [RAMInstr.copy rT rZ] c) (t' := 1)
          (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => rfl) (by rfl)
        have h12 := det_seq h1 hP' (fun c c' ⟨hW, _, _, _⟩ hc' => hc' ▸
          ⟨m0, r0, acc, new, m + rem, false,
            (WrInv.set (c' := execs [RAMInstr.copy rT rZ] c) h13 hW rT
              (Or.inr (Or.inl rfl)) (c.data.regs rZ) rfl).mono (by omega),
            by simp [exec, RAMData.set, hW.pre.zero]⟩)
        have hdM := hgM (new ++ [false]) rem iVal sbVal
        have hdAll := det_seq (DetB.len_eq h12 (by omega : 1 + 11 = 12)) hdM
          (fun c _ ⟨hW, hN, hSB, hI⟩ ⟨rfl, hq2⟩ => by
            have hW1 := (WrInv.set (c' := execs [RAMInstr.copy rT rZ] c) h13 hW rT
              (Or.inr (Or.inl rfl)) (c.data.regs rZ) rfl).mono
              (k' := (m + rem) + 1) (by omega)
            have hT1 : (execs [RAMInstr.copy rT rZ] c).data.regs rT = 0 := by
              simp [exec, RAMData.set, hW.pre.zero]
            obtain ⟨hW2, hR2⟩ := hq2 m0 r0 acc new (m + rem) false hW1 hT1
            exact ⟨hW2,
              (hR2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN,
              (hR2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hSB,
              (hR2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI⟩)
        refine DetB.len_eq (hdAll.mono' (fun _ h => h)
          (fun _ _ _ ⟨_, hWM, hNM, hSBM, hIM⟩ => ?_) (by omega)) (by omega)
        have hrep : [false] ++ List.replicate m false = List.replicate (m + 1) false := rfl
        exact ⟨hWM.new_eq (by rw [List.append_assoc, hrep]), hNM, hSBM, hIM⟩
  obtain ⟨gZ, hgZ⟩ := zeroLoop 8 (o + 3 + 1) hElse
  let gIte : RAMCfg numRegs → RAMCfg numRegs := fun c =>
    if condHolds c (.lt rX rD) then
      gC (execs [RAMInstr.bin .add rSB rSB rONE] (goto c (o + 3 + 96 + 2)))
    else
      goto (gZ (goto c (o + 3 + 1))) (o + 3 + (96 + 2 + 153))
  let gFull : RAMCfg numRegs → RAMCfg numRegs := fun c =>
    execs [RAMInstr.bin .sub rI rI rONE]
      (gIte (execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c)))
  refine ⟨gFull, fun k => ?_⟩
  by_cases hk : k + 1 ≤ 66
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p)
      o (wireByte66Step lenR o).length 200 gFull _).mono'
      (fun _ h => hk h.1) (fun _ _ _ h => h) le_rfl
  set j := 66 - (k + 1) with hj_def
  have hj66 : 66 - k = j + 1 := by omega
  have hEncLen : (BitCodec.encode ad).length = 9 * ad.length + 1 := list_bv8_encode_length ad
  have hS_bl := DetB.len_eq
    (det_straight (spec := spec) (w := w) (M := M) (p := p) blobLen o hBlB)
    (rfl : blobLen.length = 2)
  have hS_addX := DetB.len_eq
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.bin .add rX rSB rONE]
      (o + 2) hAddX)
    (rfl : ([RAMInstr.bin .add rX rSB rONE]).length = 1)
  have hS_subI := DetB.len_eq
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.bin .sub rI rI rONE]
      (o + 3 + 251) (by simpa [Nat.add_assoc] using hSubI))
    (rfl : ([RAMInstr.bin .sub rI rI rONE]).length = 1)
  have hPreStep : ∀ c, Wire66Inv w lenR m0 r0 acc ad x (k + 1) c →
      SafeAll w blobLen c ∧
      SafeAll w [RAMInstr.bin .add rX rSB rONE] (execs blobLen c) ∧
      let c2 := execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c)
      WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 * (k + 1)) c2 ∧
      c2.data.regs rI = k + 1 ∧
      c2.data.regs rN = x + 1 ∧
      c2.data.regs rSB = 9 * min j ad.length ∧
      c2.data.regs rD = 9 * ad.length + 1 ∧
      c2.data.regs rX = 9 * min j ad.length + 1 := by
    intro c ⟨_, hI, hN, hSB, hW⟩
    have hbl := blob_len' h13 hW hBl hpC (fits_mono hF (by omega)) hN
    have hSB1 : (execs blobLen c).data.regs rSB = 9 * min j ad.length := by
      rw [hbl.2.2.2 rSB (by decide), hSB]
    have hONE1 : (execs blobLen c).data.regs rONE = 1 := hbl.2.1.pre.one
    have hle : 9 * min j ad.length + 1 ≤ 586 := by
      have := Nat.min_le_left j ad.length; omega
    have hsafeX : SafeAll w [RAMInstr.bin .add rX rSB rONE] (execs blobLen c) := by
      have hfX : Fits w ((execs blobLen c).data.regs rSB + (execs blobLen c).data.regs rONE) := by
        rw [hSB1, hONE1]
        exact fits_mono hF (by omega)
      simp [SafeAll, Safe, RAMBinOp.eval, hfX]
    let c2 := execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c)
    have hW2 : WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 * (k + 1)) c2 :=
      WrInv.set (c' := c2) h13 hbl.2.1 rX (Or.inl rfl) _ rfl
    refine ⟨hbl.1, hsafeX, hW2,
      by simp [exec, RAMData.set, hbl.2.2.2 rI (by decide), hI],
      by simp [exec, RAMData.set, hbl.2.2.2 rN (by decide), hN],
      by simp [exec, RAMData.set, hSB1],
      by simp [exec, RAMData.set, hbl.2.2.1, hEncLen],
      by simp [exec, RAMData.set, RAMBinOp.eval, hSB1, hONE1]⟩
  have hHead1 := hS_bl.mono'
    (Pre' := Wire66Inv w lenR m0 r0 acc ad x (k + 1))
    (Q' := fun c c' => c' = execs blobLen c) (t' := 2)
    (fun c hc => (hPreStep c hc).1) (fun _ _ _ _ => rfl) (by rfl)
  have hHead2 := hS_addX.mono'
    (Pre' := fun c1 => ∃ c0, Wire66Inv w lenR m0 r0 acc ad x (k + 1) c0 ∧ c1 = execs blobLen c0)
    (Q' := fun c1 c2 => c2 = execs [RAMInstr.bin .add rX rSB rONE] c1) (t' := 1)
    (fun _ ⟨c0, hc0, h1⟩ => h1 ▸ (hPreStep c0 hc0).2.1) (fun _ _ _ _ => rfl) (by rfl)
  have hHead12 := DetB.len_eq
    (det_seq hHead1 hHead2 (fun c _ hc rfl => ⟨c, hc, rfl⟩))
    (by omega : 2 + 1 = 3)
  let MidPre : RAMCfg numRegs → Prop := fun c2 =>
    WrInv w lenR m0 r0 acc ((List.range j).flatMap (fit66Chunk ad)) (8 + 8 * k) c2 ∧
    c2.data.regs rI = k + 1 ∧
    c2.data.regs rN = x + 1 ∧
    c2.data.regs rSB = 9 * min j ad.length ∧
    c2.data.regs rD = 9 * ad.length + 1 ∧
    c2.data.regs rX = 9 * min j ad.length + 1
  let MidPost : RAMCfg numRegs → Prop := fun c3 =>
    WrInv w lenR m0 r0 acc ((List.range (j + 1)).flatMap (fit66Chunk ad)) (8 * k) c3 ∧
    c3.data.regs rI = k + 1 ∧
    c3.data.regs rN = x + 1 ∧
    c3.data.regs rSB = 9 * min (j + 1) ad.length
  have hBranch : DetB (spec := spec) w M p (o + 3) 251 MidPre gIte (fun _ c3 => MidPost c3) 160 := by
    by_cases hja : j < ad.length
    · have hmin0 : min j ad.length = j := Nat.min_eq_left (by omega)
      have hmin1 : min (j + 1) ad.length = j + 1 := Nat.min_eq_left (by omega)
      have hj65 : j ≤ 65 := by omega
      have hch_eq : fit66Chunk ad j = BitCodec.encode ad[j] := by simp [fit66Chunk, hja]
      have hAddSB' := (DetB.len_eq
        (det_straight (spec := spec) (w := w) (M := M) (p := p)
          [RAMInstr.bin .add rSB rSB rONE] (o + 3 + 96 + 2) hAddSB)
        (rfl : ([RAMInstr.bin .add rSB rSB rONE]).length = 1)).mono'
        (Pre' := MidPre)
        (Q' := fun d d' => d' = execs [RAMInstr.bin .add rSB rSB rONE] d) (t' := 1)
        (fun d ⟨hW, _, _, hSB, _, _⟩ => by
          have hfSB : Fits w (d.data.regs rSB + d.data.regs rONE) := by
            rw [hSB, hmin0, hW.pre.one]
            exact fits_mono hF (by omega)
          simp [SafeAll, Safe, RAMBinOp.eval, hfSB])
        (fun _ _ _ _ => rfl) (by rfl)
      have hThenD := DetB.len_eq
        (det_seq hAddSB' (hgC (9 * j + 1) (by rw [hEncLen]; omega) (by omega) (BitCodec.encode ad[j])
            (encode_bitVec_length ad[j]) (fun t ht => list_bv8_encode_slice ad j hja t ht)
            ((List.range j).flatMap (fit66Chunk ad)) (8 * k) (k + 1))
          (fun d d' ⟨hW, hI, hN, hSB, _, _⟩ hd' => hd' ▸
            ⟨WrInv.set (c' := execs [RAMInstr.bin .add rSB rSB rONE] d) h13 hW rSB
               (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
               (d.data.regs rSB + d.data.regs rONE) rfl,
             by simp [exec, RAMData.set, hN],
             by simp [exec, RAMData.set, RAMBinOp.eval, hSB, hmin0, hW.pre.one],
             by simp [exec, RAMData.set, hI]⟩))
        (by omega : 1 + 19 * 8 = 153)
      have hIteT := DetB.len_eq
        (det_ite_true (.lt rX rD) (le := 96) (Pre := MidPre) hbr hjmp hThenD
          (fun d _ ⟨_, _, _, _, hD, hX⟩ => by simp [condHolds, hX, hD, hmin0]; omega)
          (fun d _ ⟨hW, hI, hN, hSB, hD, hX⟩ =>
            ⟨⟨wrPre_goto _ hW.pre, hW.mem, hW.frame⟩, hI, hN, hSB, hD, hX⟩))
        (by omega : 96 + 2 + 153 = 251)
      refine det_of ((hIteT.congr_f (fun d ⟨_, _, _, _, _, hD, hX⟩ => by
        have hcnd : condHolds d (.lt rX rD) = true := by simp [condHolds, hX, hD, hmin0]; omega
        simp [gIte, hcnd])).mono (fun _ h => h) ?_ (by omega))
      rintro d d' ⟨_, hM⟩ ⟨hpc', rfl, _, hWC, hNC, hSBC, hIC⟩
      refine ⟨hpc', ?_, hIC, hNC, ?_⟩
      · refine hWC.new_eq ?_
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hch_eq]
      · rw [hmin1]; omega
    · have hmin0 : min j ad.length = ad.length := Nat.min_eq_right (by omega)
      have hmin1 : min (j + 1) ad.length = ad.length := Nat.min_eq_right (by omega)
      have hch_eq : fit66Chunk ad j = List.replicate 8 false := by simp [fit66Chunk, hja]
      have hElseD := DetB.len_eq
        (hgZ ((List.range j).flatMap (fit66Chunk ad)) (8 * k) (k + 1) (9 * ad.length))
        (by omega : 12 * 8 = 96)
      have hIteF := DetB.len_eq
        (det_ite_false (.lt rX rD) (lt := 153) (Pre := MidPre) hbr hjmp hElseD
          (fun d _ ⟨_, _, _, _, hD, hX⟩ => by simp [condHolds, hX, hD, hmin0])
          (fun d _ ⟨hW, hI, hN, hSB, _, _⟩ =>
            ⟨⟨wrPre_goto _ hW.pre, hW.mem, hW.frame⟩, hN, by simpa [hmin0] using hSB, hI⟩))
        (by omega : 96 + 2 + 153 = 251)
      refine det_of ((hIteF.congr_f (fun d ⟨_, _, _, _, _, hD, hX⟩ => by
        have hcnd : condHolds d (.lt rX rD) = false := by simp [condHolds, hX, hD, hmin0]
        simp [gIte, hcnd])).mono (fun _ h => h) ?_ (by omega))
      rintro d d' ⟨_, _⟩ ⟨hpc', rfl, hWC, hNC, hSBC, hIC⟩
      refine ⟨hpc', ?_, ?_, ?_, ?_⟩
      · refine (WrInv.mk (wrPre_goto _ hWC.pre) hWC.mem hWC.frame).new_eq ?_
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hch_eq]
      · exact hIC
      · exact hNC
      · rw [hmin1]; exact hSBC
  have hSubD := hS_subI.mono'
    (Pre' := MidPost)
    (Q' := fun c3 c4 => c4 = execs [RAMInstr.bin .sub rI rI rONE] c3) (t' := 1)
    (fun c3 ⟨hW, hI, _, _⟩ => by
      have hfI : Fits w k := fits_mono hF (by omega)
      simp [SafeAll, Safe, RAMBinOp.eval, hI, hW.pre.one, hfI])
    (fun _ _ _ _ => rfl) (by rfl)
  have h12 := det_seq hHead12 hBranch (fun c _ hc ⟨rfl, rfl⟩ => by
    obtain ⟨_, _, hW2, hI2, hN2, hSB2, hD2, hX2⟩ := hPreStep c hc
    exact ⟨hW2.mono (by omega), hI2, hN2, hSB2, hD2, hX2⟩)
  have h123 := det_seq (DetB.len_eq h12 (by omega : 3 + 251 = 254)) hSubD
    (fun _ _ _ ⟨_, hM⟩ => hM)
  refine DetB.len_eq (h123.mono' (fun _ h => h)
    (fun c _ _ ⟨⟨_, hW3, hI3, hN3, hSB3⟩, rfl⟩ => ?_) (by omega))
    (by simp [wireByte66Step_length])
  set c3 := gIte (execs [RAMInstr.bin .add rX rSB rONE] (execs blobLen c))
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · show (execs [RAMInstr.bin .sub rI rI rONE] c3).data.regs rI = k
    simp only [execs, exec, RAMData.set, Function.update_self, RAMBinOp.eval, hI3, hW3.pre.one]
    omega
  · show (execs [RAMInstr.bin .sub rI rI rONE] c3).data.regs rN = x + 1
    simp only [execs, exec, RAMData.set]
    rw [Function.update_of_ne (by decide)]
    exact hN3
  · show (execs [RAMInstr.bin .sub rI rI rONE] c3).data.regs rSB = 9 * min (66 - k) ad.length
    simp only [execs, exec, RAMData.set]
    rw [Function.update_of_ne (by decide), hj66]
    exact hSB3
  · rw [hj66]
    exact WrInv.set (c' := execs [RAMInstr.bin .sub rI rI rONE] c3) h13 hW3 rI
      (Or.inr (Or.inr (Or.inl rfl))) _ rfl

/-- **`wireBytesVec66SerCode π lenR`** emits `BitCodec.encode (fitBytesN 66 ad)` (`528` bits) in
`(navCode π).length + 13337` steps from `NSerPre ... 600` (`600` bits headroom covers the 66-byte
`9 * 66 + 1 = 595`-bit `List` cursor unconditionally at all `w > 0`). -/
theorem wireBytesVec66_det {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : ℕ)
    (ad : (B 66).denote) (acc : List Bool)
    (hc : BlockAt p o (wireBytesVec66SerCode π lenR o)) :
    ∃ g, DetB (spec := spec) w M p o ((navCode π).length + 261)
      (NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc 593) g
      (WrPost w lenR acc (BitCodec.encode (fitBytesN 66 ad))) ((navCode π).length + 13337) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc (rfl : (navCode π).length = (navCode π).length)
  have hrest' : BlockAt p (o + (navCode π).length)
      ([RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] ++
        loopC (.eq rI rZ) (o + (navCode π).length + 4) (wireByte66Step lenR)) := by
    simpa [wireBytesVec66SerCode, List.append_assoc] using hrest
  have hProLen :
      ([RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66]).length = 4 := rfl
  obtain ⟨hPro, hLoop⟩ := blockAt_app hrest' hProLen
  obtain ⟨hbr, hjmp, hBody⟩ := loopC_parts hLoop
  let PreBody : RAMCfg numRegs → Prop := fun c =>
    NSerPre w (aEnc ℓ Pt) lenR hb H R (B 66) ad π acc 593 c ∧
    c.data.regs rX = navFrom c.data.mem R π
  obtain ⟨gRest, hRest⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + (navCode π).length) (len := 261) (t := 13337)
    PreBody
    (fun c => (c.data.mem, c.data.regs, c.data.regs rX))
    (fun par c => PreBody c ∧ (c.data.mem, c.data.regs, c.data.regs rX) = par)
    (WrPost w lenR acc (BitCodec.encode (fitBytesN 66 ad)))
    (fun _ h => ⟨h, rfl⟩)
    (fun ⟨m0, r0, x⟩ => by
      by_cases hV : BlobAt w m0 hb H x (BitCodec.encode ad) ∧ H ≤ r0 rC ∧ Fits w (x + 595)
      · obtain ⟨hBl, hpC, hF⟩ := hV
        obtain ⟨gB, hB⟩ := wireByte66Step_det (spec := spec) (M := M) hw lenR h13 m0 r0 acc ad
          hb H x ((o + (navCode π).length) + 4 + 1) hBl hpC hF hBody
        have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ)
          (Wire66Inv w lenR m0 r0 acc ad x) hbr hjmp
          (fun k c pc' ⟨h1, h2, h3, h4, h5⟩ =>
            ⟨h1, h2, h3, h4, ⟨wrPre_goto pc' h5.pre, h5.mem, h5.frame⟩⟩)
          (fun c _ ⟨_, hI0, _, _, h5⟩ => by simp [condHolds, hI0, h5.pre.zero])
          (fun k c _ ⟨_, hIS, _, _, h5⟩ => by simp [condHolds, hIS, h5.pre.zero])
          hB 66
        have hA := (DetB.len_eq
          (det_straight (spec := spec) (w := w) (M := M) (p := p)
            [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66]
            (o + (navCode π).length) hPro)
          (rfl : _ = 4)).mono'
          (Pre' := fun c => PreBody c ∧ (c.data.mem, c.data.regs, c.data.regs rX) = (m0, r0, x))
          (Q' := fun c c' => c' = execs
            [RAMInstr.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] c) (t' := 4)
          (fun c ⟨⟨hNP, _⟩, hpar⟩ => by
            cases hpar
            have hf66 : Fits w 66 := fits_mono hNP.wrPre.fit (by omega)
            have hf0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
            have hfx1 : Fits w (c.data.regs rX + 1) := fits_mono hF (by omega)
            simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hNP.wrPre.one, hfx1, hf0, hf66])
          (fun _ _ _ _ => rfl) (by rfl)
        have hAL := det_seq hA hL (fun c _ ⟨⟨hNP, _⟩, hpar⟩ rfl => by
          cases hpar
          refine ⟨le_rfl,
            by simp [exec, RAMData.set],
            by simp [exec, RAMData.set, RAMBinOp.eval, hNP.wrPre.one],
            by simp [exec, RAMData.set],
            ?_⟩
          refine (wrInv_init (wrPre_mono hNP.wrPre (by omega : 8 * 66 ≤ 593))).congr h13
            (by simp [exec, RAMData.set])
            (fun i _ _ h3 _ h5 h6 => ?_)
          simp [exec, RAMData.set, h3, h5, h6])
        refine ⟨_, DetB.len_eq (hAL.mono' (fun _ h => h)
          (fun c _ ⟨_, hpar⟩ ⟨_, _, _, _, _, hW⟩ => ?_)
          (by omega))
          (by rw [wireByte66Step_length])⟩
        intro _
        cases hpar
        exact wrPost_of_inv (hW.new_eq (fit66Prefix_66_eq_encode ad))
      · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p)
          (o + (navCode π).length) 261 13337 id _).mono'
          (fun c ⟨⟨hNP, hX⟩, hpar⟩ => ?_) (fun _ _ _ h => fun _ => h) le_rfl⟩
        cases hpar
        obtain ⟨_, _, hBl⟩ := hNP.repr
        rw [← hX] at hBl
        have hae : aEnc ℓ Pt (.bytes 66) ad = BitCodec.encode ad := rfl
        rw [hae] at hBl
        have hwf1 : 1 ≤ wordsFor w (BitCodec.encode ad).length := by
          have h0lt : 0 < (BitCodec.encode ad).length := by rw [list_bv8_encode_length]; omega
          have hlt := wordsFor_lt hw h0lt
          rw [Nat.zero_div] at hlt
          omega
        exact hV ⟨hBl, hNP.hpLeC,
          fits_mono hNP.wrPre.fit (by have := hBl.2.2.1; have := hNP.hpLeC; omega)⟩)
  exact ⟨_, det_after_navSer h13 hnav hRest⟩

/-- Root product serializer `(.prod (B 66) u)` pairing `wireBytesVec66SerCode [false]` with any
`NSerI` `S2` at `[true]` whose output has `≥ 65` bits (`528 + 65 = 593` bits headroom). -/
@[expose] def nserProd66 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {u : Ty (atomicSig ℓ Pt)}
    (S2 : NSerI w sEnc lenR u [true])
    (hB65 : ∀ y : u.denote, 65 ≤ (S2.bits y).length) :
    NSerI w sEnc lenR (.prod (B 66) u) [] where
  code o :=
    wireBytesVec66SerCode [false] lenR o ++
      S2.code (o + ((navCode ([false] : List Bool)).length + 261))
  len := ((navCode ([false] : List Bool)).length + 261) + S2.len
  code_length _ := by simp [wireBytesVec66SerCode_length, S2.code_length]
  qfree o := (qfree_wireBytesVec66 [false] lenR o).append (S2.qfree _)
  bits v := BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2
  time v := ((navCode ([false] : List Bool)).length + 13337) + S2.time v.2
  bits_le_time v := by
    have h1 : (BitCodec.encode (fitBytesN 66 v.1)).length = 528 :=
      vector_bv8_length (fitBytesN 66 v.1)
    have h2 := S2.bits_le_time v.2
    simp only [List.length_append, h1]
    omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (wireBytesVec66SerCode_length [false] lenR o)
    obtain ⟨g1, h1⟩ := wireBytesVec66_det (ℓ := ℓ) (Pt := Pt) (spec := spec) hw h13
      [false] M p o hb H R v.1 acc hb1
    rw [← sEnc_eq_aEnc] at h1
    have hlen66 : (BitCodec.encode (fitBytesN 66 v.1)).length = 528 :=
      vector_bv8_length (fitBytesN 66 v.1)
    have h65 := hB65 v.2
    have h1' := h1.mono'
      (Pre' := NSerPre w sEnc lenR hb H R (.prod (B 66) u) v [] acc
        (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length)
      (fun c hc' => by
        obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
        refine ⟨wrPre_mono hc'.wrPre (by simp only [List.length_append, hlen66]; omega),
          hc'.root, hc'.hpLeC,
          navIn_append _ _ _ ([] : List Bool) false hc'.navIn (by simp; omega), ?_⟩
        simpa [navFrom] using hr1)
      (fun _ _ _ hq => hq) le_rfl
    obtain ⟨g2, h2⟩ := S2.ok (spec := spec) M p
      (o + ((navCode ([false] : List Bool)).length + 261)) hb H R v.2
      (acc ++ BitCodec.encode (fitBytesN 66 v.1)) hb2
    have h12 := det_seq h1' h2 (fun c _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (BitCodec.encode (fitBytesN 66 v.1) ++ S2.bits v.2).length =
          (BitCodec.encode (fitBytesN 66 v.1)).length + (S2.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ ([] : List Bool) true hc'.navIn (by simp; omega))
        (by simpa [navFrom] using hr2) hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => wrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl⟩

/-- Assembled `NSerI` for `(wireOtccaTargetIface ℓ Pt).dom g₀` whose `nwSerCode` is identical to
`wireOtccaChalSerCode ℓ Pt w g₀`. -/
@[expose] def wireOtccaChalNSer (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    (g₀ : OTCCATag) : NSerI w sEnc regQ ((wireOtccaTargetIface ℓ Pt).dom g₀) [] :=
  match g₀ with
  | .enc =>
      nserPrefixed regQ_ge13 [true, false]
        (nserProd66 hw regQ_ge13
          (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
            (.prod wireSignalHdrT PlainT)
            (by rfl) [true])
          (fun (hm : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote ×
              (PlainT (ℓ := ℓ) (Pt := Pt)).denote) => by
            rcases hm with ⟨⟨⟨ver, rk, ctr, pctr⟩, pq, addrs⟩, m⟩
            rw [flatSer_bits (t := .prod wireSignalHdrT PlainT)]
            have hver : (BitCodec.encode ver).length = 8 := encode_bitVec_length ver
            have hctr : (BitCodec.encode ctr).length = 32 := encode_bitVec_length ctr
            have hpctr : (BitCodec.encode pctr).length = 32 := encode_bitVec_length pctr
            change (((BitCodec.encode ver ++ (BitCodec.encode rk ++
                (BitCodec.encode ctr ++ BitCodec.encode pctr))) ++
                (BitCodec.encode pq ++ BitCodec.encode addrs)) ++ BitCodec.encode m).length ≥ 65
            simp only [List.length_append, hver, hctr, hpctr]
            omega))
  | .dec =>
      nserPrefixed regQ_ge13 [true, true]
        (nserProd66 hw regQ_ge13
          (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
            (.prod (B 32) U64) (by rfl) [true])
          (fun (wc : ((B 32).prod U64 : Ty (atomicSig ℓ Pt)).denote) => by
            rcases wc with ⟨w0, tag⟩
            rw [flatSer_bits (t := .prod (B 32) U64)]
            have htagL : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
            have hw0L : (BitCodec.encode w0).length = 9 * w0.length + 1 :=
              list_bv8_encode_length w0
            change (BitCodec.encode w0 ++ BitCodec.encode tag).length ≥ 65
            simp only [List.length_append, hw0L, htagL]
            omega))

theorem wireOtccaChalNSer_bits (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ} (hw : 0 < w)
    (g₀ : OTCCATag) (x : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote) :
    (wireOtccaChalNSer ℓ Pt hw g₀).bits x =
      BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + WireG ℓ).Domain) := by
  cases g₀
  · rcases x with ⟨ad, h, m⟩
    dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66]
    rw [flatSer_bits (t := .prod wireSignalHdrT PlainT)]
    change [true, false] ++ (BitCodec.encode (fitBytesN 66 ad) ++
        (((wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode h ++ BitCodec.encode m)) =
      true :: false :: (BitCodec.encode (fitBytesN 66 ad) ++
        (BitCodec.encode (wireSignalHdrOfV h) ++ BitCodec.encode m))
    rw [← sLay_layEnc wireSignalHdrT _ h, sLay_wireSignalHdr_layEnc _ h]
    rfl
  · rcases x with ⟨ad, w0, tag⟩
    dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66]
    rw [flatSer_bits (t := .prod (B 32) U64)]
    rfl

private theorem nwSerCode_wireOtccaChalNSer_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ}
    (hw : 0 < w) (g₀ : OTCCATag) (o : ℕ) :
    nwSerCode (wireOtccaChalNSer ℓ Pt hw g₀) regX o = wireOtccaChalSerCode ℓ Pt w g₀ o ∧
    5 + (wireOtccaChalNSer ℓ Pt hw g₀).len + 5 = wireOtccaChalSerLen ℓ Pt w g₀ := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀ <;>
    refine ⟨by dsimp only [nwSerCode, wireOtccaChalNSer, wireOtccaChalSerCode, nserPrefixed,
        nserProd66]
               simp only [List.append_assoc, Nat.add_assoc, List.length_cons, List.length_nil, hnav],
      by dsimp only [wireOtccaChalNSer, wireOtccaChalSerLen, nserPrefixed, nserProd66]
         rw [hnav]; simp only [List.length_cons, List.length_nil]; omega⟩

/-- Per-input step bound for `wireOtccaChalSerCode ℓ Pt w g₀`. -/
@[expose] def wireOtccaChalTSer (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (g₀ : OTCCATag) → ((wireOtccaTargetIface ℓ Pt).dom g₀).denote → ℕ
  | .enc, (_, hm) =>
      48 * (2 + 528 + ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod wireSignalHdrT PlainT) (by rfl) [true]).bits hm).length) + 2 ^ 15
  | .dec, (_, wc) =>
      48 * (2 + 528 + ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod (B 32) U64) (by rfl) [true]).bits wc).length) + 2 ^ 15

/-- **Unconditional `Codec.SerFOK` for `wireOtccaChalSerCode`** within `48 * qLen + 2 ^ 15` steps! -/
theorem wireOtccaChalSerCode_serFOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (g₀ : OTCCATag) (o hb : ℕ) (hc : BlockAt p o (wireOtccaChalSerCode ℓ Pt w g₀ o)) :
    SerFOK (spec := spec) w M (aEnc ℓ Pt) p o (wireOtccaChalSerLen ℓ Pt w g₀) hb regX regC regQ
      (SerKeepN regQ) ((wireOtccaTargetIface ℓ Pt).dom g₀) (wireOtccaChalTSer ℓ w Pt g₀)
      (fun n ws x =>
        ws = packBits w (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length) := by
  obtain ⟨hcode, hlen⟩ := nwSerCode_wireOtccaChalNSer_eq ℓ Pt hw g₀ o
  rw [← hcode] at hc
  rw [← hlen, ← sEnc_eq_aEnc]
  refine nwSer_serFOK_of (spec := spec) hw regQ_ge13 (wireOtccaChalNSer ℓ Pt hw g₀) M p o hb regX
    (fun _ h => h)
    (fun x => by
      cases g₀
      · rcases x with ⟨ad, hm⟩
        have htl := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod wireSignalHdrT PlainT) (by rfl) [true] hm
        have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod wireSignalHdrT PlainT) [true] ≤
            4096 := by
          dsimp only [flatTimeConst, wireSignalHdrT, PlainT, ReductionDsl.PK, ReductionDsl.U32]
          decide
        have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
        dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66, wireOtccaChalTSer]
        simp only [List.length_cons, List.length_nil, hnav] at htl ⊢
        omega
      · rcases x with ⟨ad, wc⟩
        have htl := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod (B 32) U64) (by rfl) [true] wc
        have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod (B 32) U64) [true] ≤ 4096 := by
          dsimp only [flatTimeConst, B, U64]
          decide
        have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
        dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66, wireOtccaChalTSer]
        simp only [List.length_cons, List.length_nil, hnav] at htl ⊢
        omega)
    (fun x => by rw [wireOtccaChalNSer_bits]; exact ⟨rfl, rfl⟩)
    hc

end WireSer66

/-! ## 3. Concrete `AnsPred`s, `QueryCodeOKOn` / `QueryCodeOKAt`, and `RedGenOK` for all 9 fields -/

section FsGenOK


/-- Answer predicate on an `fsTbl` primitive call: encoded bit length `≤ fsPrimAnsCap ℓ n sOp`. -/
@[expose] def fsCovPrimAns (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (n : ℕ) :
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) →
      (((fsTbl ℓ Pt pe C encT o.1).get o.2).raw).denote → Prop
  | ⟨Sum.inl _, h⟩, _ => nomatch h
  | ⟨Sum.inr (Sum.inl ptOp), _⟩, y =>
      match ptOp, y with
      | .ptEncPk, y =>
          ((instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
            fsPrimAnsCap ℓ n .ptEnc
  | ⟨Sum.inr (Sum.inr symOp), _⟩, y =>
      ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y)).length ≤
        fsPrimAnsCap ℓ n (.sym symOp)

/-- Concrete `AnsPred` for `fsaeadPubQC` (`pubRed`), including `NatLeavesLt (2 ^ 58)` and
`ValFitsW w` on `.inl (.inr (.inr g₀))` via `sLayPtDesCodeCap w hw (2 ^ 58 - 1)`. -/
@[expose] def fsPubPadA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    AnsPred (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw))
  | .inl (.inl o), _, y => fsCovPrimAns ℓ Pt n o y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), _, y =>
      let hnt := adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀) hnt) y).length ≤
        fsPubAnsCap ℓ q g₀ ∧
      NatLeavesLt (2 ^ 58) ((fsaeadPubTargetIface ℓ Pt).cod g₀) y ∧
      ValFitsW w (aEnc ℓ Pt) ((fsaeadPubTargetIface ℓ Pt).cod g₀) y
  | .inr _, _, _ => False

/-- Concrete `AnsPred` for `slotOtccaQC` (`multiRed`, `multiRedAuth`, `slotSaltRed`, `slotWireRed`). -/
@[expose] def fsSlotPadA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    AnsPred (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw))
  | .inl (.inl o), _, y => fsCovPrimAns ℓ Pt n o y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), _, y =>
      let hnt := adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀) hnt) y).length ≤
        fsSlotAnsCap ℓ g₀
  | .inr _, _, _ => False

/-- Concrete `AnsPred` for `saltPrfQC` (`lSaltRed`). -/
@[expose] def fsSaltPadA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    AnsPred (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw))
  | .inl (.inl o), _, y => fsCovPrimAns ℓ Pt n o y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), _, y =>
      let hnt := adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt))
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((saltPrfTargetIface ℓ Pt).cod g₀) hnt) y).length ≤ 2048
  | .inr _, _, _ => False

/-- Concrete `AnsPred` for `wireOtccaQC` (`lWireRed`). -/
@[expose] def fsWirePadA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
  | .inl (.inl o), _, y => fsCovPrimAns ℓ Pt n o y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), _, y =>
      let hnt := adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((wireOtccaTargetIface ℓ Pt).cod g₀) hnt) y).length ≤
        fsWireAnsCap ℓ n g₀
  | .inr _, _, _ => False

/-- Concrete `AnsPred` for `fsCoinQC` (`prgRedZero`, `prgRedAuth`). -/
@[expose] def fsCoinPadA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    AnsPred (fsCoinPadIfaceR ℓ Pt C encT w hw)
  | .inl (.inl o), _, y => fsCovPrimAns ℓ Pt n o y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), _, _ => nomatch g₀
  | .inr _, _, _ => False

private theorem valFitsW_of_sessCod_len {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hcap : Fits w cap) (sOp : SessOp)
    (hadm : adm ℓ Pt (sessCodTy ℓ Pt sOp) = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (sessCodTy ℓ Pt sOp) (adm_noTbl _ hadm)) = true)
    (y : (sessCodTy ℓ Pt sOp).denote)
    (hy : ((instBitCodecSessCod ℓ Pt sOp).encode (sessCodIn ℓ Pt sOp y)).length ≤ cap) :
    ValFitsW w (aEnc ℓ Pt) (sessCodTy ℓ Pt sOp) y := by
  have hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sessCodTy ℓ Pt sOp) (adm_noTbl _ hadm)) y).length =
      ((instBitCodecSessCod ℓ Pt sOp).encode (sessCodIn ℓ Pt sOp y)).length := by
    rw [sLayPt_layEnc_eq_sLay]
    exact congrArg List.length (sessCodLay_layEnc sOp y)
  exact valFitsW_of_layNoNatTag _ hno y (fits_mono hcap (hlen ▸ hy))

/-- Every `fsCovPrimAns`-valid primitive answer satisfies `ValFitsW w` once `fsPrimAnsCap` fits `w`. -/
theorem valFitsW_of_fsCovPrimAns {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (y : (((fsTbl ℓ Pt pe C encT o.1).get o.2).raw).denote)
    (hy : fsCovPrimAns ℓ Pt n o y) :
    ValFitsW w (aEnc ℓ Pt) (((fsTbl ℓ Pt pe C encT o.1).get o.2).raw) y := by
  revert y hy
  rcases o with ⟨op, ho⟩
  rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    exact fun y hy => valFitsW_of_sessCod_len (hcap .ptEnc) .ptEnc (by rfl) (by rfl) y hy
  · match symOp with
    | .sessionKeyPairGen =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .sessionKeyPairGen) (by rfl) (by rfl) y hy
    | .sessionRootCreateChain =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .sessionRootCreateChain) (by rfl) (by rfl) y hy
    | .chainStep =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .chainStep) (by rfl) (by rfl) y hy
    | .deriveMsgKeys =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .deriveMsgKeys) (by rfl) (by rfl) y hy
    | .aes256CbcEnc =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .aes256CbcEnc) (by rfl) (by rfl) y hy
    | .aes256CbcDec =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .aes256CbcDec) (by rfl) (by rfl) y hy
    | .signalMsgEncode =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .signalMsgEncode) (by rfl) (by rfl) y hy
    | .signalMsgVerifyMac =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .signalMsgVerifyMac) (by rfl) (by rfl) y hy
    | .hmacSha256Op wOp =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym (.hmacSha256Op wOp)) (by rfl) (by rfl) y hy
    | .aes256EncBlock =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .aes256EncBlock) (by rfl) (by rfl) y hy
    | .aes256DecBlock =>
        exact fun y hy => valFitsW_of_sessCod_len (hcap _) (.sym .aes256DecBlock) (by rfl) (by rfl) y hy

private theorem desFOKN_mono_tD {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {inp off inLen dstR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tD₁ tD₂ : ℕ → ℕ}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD₁ In)
    (hle : ∀ bs v, In bs v → tD₁ bs.length ≤ tD₂ bs.length) :
    DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD₂ In := by
  intro pre bs v hv
  obtain ⟨g, hg⟩ := h pre bs v hv
  have h1 := hle bs v hv
  refine ⟨g, block_mono hg
    (fun c _ ⟨hO, hL, hW, hC, hb0, hbhp, hF⟩ =>
      ⟨hO, hL, hW, hC, hb0, hbhp, fits_mono hF (by omega)⟩)
    (fun c c' _ _ _ ⟨hR, hle1, hle2, hbel, hq, hK⟩ =>
      ⟨hR, hle1, by omega, hbel, hq, hK⟩) h1⟩

open Classical in
/-- Tag-local AND site-relativized (`Qx`) native `PrimOKCOn` for `codeQueryN`. -/
theorem queryPrimOKN_atTag_on {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag) (Qx : (I.dom g).denote → Prop)
    (hAg : ∀ x y, A g x y ↔ A₀ g x y)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, Qx x → OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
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
    PrimOKCOn (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 Qx
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) := by
  have hOut' : ∀ n ws x, Qx x → OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hQx hO
    obtain ⟨hws, hn⟩ := hOut n ws x hQx hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]
    simpa using hdec x hQx
  refine ⟨codeQueryN_length hlS hlG hlD, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (L (envHead ρ)) + 12, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o _ hblk x ρ' hQx hb
  simp only [CompOKGAt, envHead_cons]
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
  have hH := det_seq_block (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, _, _, _, _, hfit, -⟩ := hc
        exact qSeg1_safe _ c (fits_mono hfit (by omega)))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, _⟩ := framePre_head hc
      obtain ⟨_, _, _, _, _, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      refine ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], ?_⟩
      rw [hC]; exact fits_mono hfit (by omega))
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
    exact fits_mono hF (by omega)
  have hin : ∀ c, PreQ c → ∃ rest,
      queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc
    obtain ⟨⟨_, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec'⟩ := hOut' _ _ x hQx hO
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
    exact ⟨fits_mono hF (show (aEncG a).length ≤ _ by omega),
      fits_mono hF (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega)⟩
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
      exact fits_mono hF (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega)
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; exact hfd
    · rw [hne c a regC (by decide)]
      exact fits_mono hF (show c.data.regs regC + (aEncG a).length + tD (bsf a).length ≤ _ by omega)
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
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
    obtain ⟨_, _, h0, hwin, hbhp, hfit', -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOut' _ _ x hQx hO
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
    obtain ⟨hwslen, _, -⟩ := hOut' _ _ x hQx hO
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

/-- Sigma pair-codec split on `SaltPrfG`. -/
theorem saltPrfG_sigma_split (q : SaltPrfG.Domain) (a : SaltPrfG.Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : SaltPrfG.Domain, SaltPrfG.Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := SaltPrfG) q).encode a :=
  singleOracleSigma_encode_split q a

/-- Sigma pair-codec split on `SlotG Pt ℓ`. -/
theorem slotG_sigma_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (q : (SlotG Pt ℓ).Domain) (a : (SlotG Pt ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := SlotG Pt ℓ) q).encode a :=
  addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split q a

/-- Sigma pair-codec split on `WireG ℓ`. -/
theorem wireG_sigma_split {ℓ : ℕ} (q : (WireG ℓ).Domain) (a : (WireG ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (WireG ℓ).Domain, (WireG ℓ).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := WireG ℓ) q).encode a :=
  addOracleSigma_encode_split singleOracleSigma_encode_split singleOracleSigma_encode_split q a

/-- Sigma pair-codec split on `FsPubG Pt ℓ` (6 `FSAEADTag` summands). -/
theorem fsPubG_sigma_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (q : (FsPubG Pt ℓ).Domain) (a : (FsPubG Pt ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (FsPubG Pt ℓ).Domain, (FsPubG Pt ℓ).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := FsPubG Pt ℓ) q).encode a :=
  addOracleSigma_encode_split
    (addOracleSigma_encode_split
      (addOracleSigma_encode_split
        (addOracleSigma_encode_split
          (addOracleSigma_encode_split
            singleOracleSigma_encode_split
            singleOracleSigma_encode_split)
          singleOracleSigma_encode_split)
        singleOracleSigma_encode_split)
      singleOracleSigma_encode_split)
    singleOracleSigma_encode_split q a

/-- Uniform length-bound `AnsPred` on `fsPadIface ℓ Pt C encT W I` for `pqLenGuardBlk cap`. -/
@[expose] def padWireAnsA {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I) (cap : ℕ) :
    AnsPred (fsPadIface ℓ Pt C encT W I) :=
  let B := fsPadSurj ℓ Pt C encT W I hI
  fun g x y => (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length ≤ cap

private theorem primAdd_pair_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (q : (sessPrimSpec ℓ Pt + W).Domain) (a : (sessPrimSpec ℓ Pt + W).Range q) :
    BitCodec.encode (⟨q, a⟩ :
        Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q) =
      BitCodec.encode q ++ primAddAnsBits q a := by
  rcases q with p | wq
  · exact sessPrimAdd_encode_inl p a
  · exact sessPrimAdd_encode_inr wq a _ (hSplitW wq a)

private theorem padWire_pair_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (g : (fsPadIface ℓ Pt C encT W I).Tag)
    (x : ((fsPadIface ℓ Pt C encT W I).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT W I).cod g).denote) :
    let B := fsPadSurj ℓ Pt C encT W I hI
    B.pairCodec.encode ⟨⟨g, x⟩, y⟩ =
      B.domCodec.encode ⟨g, x⟩ ++ primAddAnsBits (B.toQ g x) (B.ansFwd g x y) := by
  intro B
  exact primAdd_pair_split hSplitW (B.toQ g x) (B.ansFwd g x y)

private theorem pqLenGuardBlk_pad_ok {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hcap : Fits w cap)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (M : RAMMacros) (p : RAMProgram numRegs) (o : ℕ) (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    @AGuardOK _ _ _ (fsPadIface ℓ Pt C encT W I) w M (padWireAnsA hI cap)
      (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
      p o 5 regQ regC regT (fun _ => 4) := by
  let B := fsPadSurj ℓ Pt C encT W I hI
  let _ := B.domCodec
  let _ := B.pairCodec
  dsimp only [pqLenGuardBlk] at hblk
  exact lenGuardOK
    (fun g x y => (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length)
    (fun _ _ _ => Iff.rfl)
    (fun g x y => by
      have hsp := padWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length =
        (B.domCodec.encode ⟨g, x⟩).length + _
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

/-- Uniform length-bound `AnsPred` on `fsCoinPadIfaceR` for `pqLenGuardBlk cap`. -/
@[expose] def coinWireAnsA {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw : 0 < w) (cap : ℕ) :
    AnsPred (fsCoinPadIfaceR ℓ Pt C encT w hw) :=
  let B := fsCoinBijR ℓ Pt C encT w hw
  fun g x y => ((instBitCodecSessCod ℓ Pt (B.toQ g x).1).encode (B.ansFwd g x y)).length ≤ cap

private theorem pqLenGuardBlk_coin_ok {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw : 0 < w) (hcap : Fits w cap)
    (M : RAMMacros) (p : RAMProgram numRegs) (o : ℕ) (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    @AGuardOK _ _ _ (fsCoinPadIfaceR ℓ Pt C encT w hw) w M (coinWireAnsA hw cap)
      (fsCoinBijR ℓ Pt C encT w hw).domCodec (fsCoinBijR ℓ Pt C encT w hw).pairCodec
      p o 5 regQ regC regT (fun _ => 4) := by
  let B := fsCoinBijR ℓ Pt C encT w hw
  let _ := B.domCodec
  let _ := B.pairCodec
  dsimp only [pqLenGuardBlk] at hblk
  exact lenGuardOK
    (fun g x y => ((instBitCodecSessCod ℓ Pt (B.toQ g x).1).encode (B.ansFwd g x y)).length)
    (fun _ _ _ => Iff.rfl)
    (fun g x y => by
      change (BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q)).length =
        (BitCodec.encode (B.toQ g x)).length + _
      have hsp : BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) =
        BitCodec.encode (B.toQ g x) ++
          (instBitCodecSessCod ℓ Pt (B.toQ g x).1).encode (B.ansFwd g x y) := rfl
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

private theorem sessCod_flatDesConst_le {ℓ : ℕ} {Pt : Type} (sOp : SessOp) :
    flatDesConst (sessCodTy ℓ Pt sOp) ≤ 1024 := by
  rcases sOp with o | o | o | _ | _ | o | _
  · cases o <;>
      (dsimp only [sessCodTy, ReductionDsl.AtomicSymOp.cod, flatDesConst, B, BV256, U64,
        PlainT, ReductionDsl.U32, ReductionDsl.PK, ReductionDsl.IdKey, ReductionDsl.PtT]
       omega)
  · cases o <;>
      (dsimp only [sessCodTy, ReductionDsl.AtomicGroupOp.cod, flatDesConst, B, BV256, U64,
        PlainT, ReductionDsl.U32, ReductionDsl.PK, ReductionDsl.IdKey, ReductionDsl.PtT]
       omega)
  · cases o <;>
      (dsimp only [sessCodTy, ReductionDsl.AtomicSpqrKemOp.cod, flatDesConst, B, BV256, U64,
        PlainT, ReductionDsl.U32, ReductionDsl.PK, ReductionDsl.IdKey, ReductionDsl.PtT,
        ReductionDsl.BV512, ReductionDsl.U8]
       omega)
  all_goals
    dsimp only [sessCodTy, flatDesConst, ReductionDsl.PK, ReductionDsl.PtT]
    omega

abbrev padDomCodec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireSurj W I) :
    BitCodec (Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
      ((fsPadIface ℓ Pt C encT W I).dom g).denote) :=
  (fsPadSurj ℓ Pt C encT W I hI).domCodec

abbrev padPairCodec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireSurj W I) :
    BitCodec (Σ q : (Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
        ((fsPadIface ℓ Pt C encT W I).dom g).denote),
      (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q) :=
  (fsPadSurj ℓ Pt C encT W I hI).pairCodec

abbrev coinDomCodecR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw).dom g).denote) :=
  (fsCoinBijR ℓ Pt C encT w hw).domCodec

abbrev coinPairCodecR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw).Tag,
        ((fsCoinPadIfaceR ℓ Pt C encT w hw).dom g).denote),
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw)).Range q) :=
  (fsCoinBijR ℓ Pt C encT w hw).pairCodec


private theorem sessPrimAdd_sym_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (symOp : ReductionDsl.AtomicSymOp)
    (ho : (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT (.inr (.inr symOp))).isSome =
      true)
    (x : ((fsPadIface ℓ Pt C encT W I).dom (.inl (.inl ⟨.inr (.inr symOp), ho⟩))).denote)
    (y : ((fsPadIface ℓ Pt C encT W I).cod (.inl (.inl ⟨.inr (.inr symOp), ho⟩))).denote) :
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    BitCodec.encode
      (⟨⟨(.inl (.inl ⟨.inr (.inr symOp), ho⟩) : (fsPadIface ℓ Pt C encT W I).Tag), x⟩, y⟩ :
        Σ q : (Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
          ((fsPadIface ℓ Pt C encT W I).dom g).denote),
        (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q) =
    BitCodec.encode ((fsPadSurj ℓ Pt C encT W I hI).toQ
        (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x) ++
      (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
  intro _ _
  cases symOp <;> exact sessPrimAdd_encode_inl (W := W) _ _

/-- Shared `PrimOKC` proof for `fsCovPrimCode` on any `fsPadIface` (`pre = [false]`)! -/
private theorem fsCovPrimCode_ok_adv {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hWL : LawfulBitCodec W.Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    {A : AnsPred (fsPadIface ℓ Pt C encT W I)}
    (hA_inl : ∀ o x y, A (.inl (.inl o)) x y ↔ fsCovPrimAns ℓ Pt n o y)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }) :
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    PrimOKC (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A
      (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
      (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W I) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (fsPadIface ℓ Pt C encT W I).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) := by
  intro instDom instPair
  let B := fsPadSurj ℓ Pt C encT W I hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain :=
    lawful_primAdd_domain ℓ Pt W hPtL hWL
  rcases o with ⟨op, ho⟩
  rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true } :=
      ⟨.inr (.inl .ptEncPk), ho⟩
    let gTag : (fsPadIface ℓ Pt C encT W I).Tag := .inl (.inl o')
    let cap := fsPrimAnsCap ℓ n .ptEnc
    let tCod := sessCodTy ℓ Pt .ptEnc
    let hnt := adm_noTbl tCod rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) .ptEnc
    have hbits : ∀ x, (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x =
        BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_add W w regQ_ge13 .ptEnc rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
          ((fsPadIface ℓ Pt C encT W I).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
          ((fsPadIface ℓ Pt C encT W I).dom g).denote)) =
        some (⟨gTag, x⟩, []) := by
      intro x
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []
      simp only [List.append_nil] at hd
      rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) I) hI (.inl o') x
    have hraw := queryPrimOKN_atTag
      (O := atomicFsOps ℓ Pt C encT) (I := fsPadIface ℓ Pt C encT W I)
      (A := A) (A₀ := padWireAnsA hI cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x) ∧
        n0 = ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16)
      (L := fun x => ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x).length + cap)
      hw0 gTag
      (fun x y => (hA_inl o' x y).trans Iff.rfl)
      (nwSerCode_length (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) regX)
      (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        nwSer_serFOK hw0 regQ_ge13 (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_pad_ok (hcap .ptEnc) hSplitW hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod rfl rfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap .ptEnc) (hbs ▸ hle)), by omega⟩)
          hblk)
      (fun x y hy => by
        have hy' := (hA_inl o' x y).mp hy
        have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) :=
          (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc .ptEnc y)
        refine ⟨(instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y),
          ⟨hlay.symm, hy'⟩, ?_⟩
        exact sessPrimAdd_encode_inl (W := W) ⟨.ptEnc, x⟩ y)
      (fun x y hy => by
        have hy' := (hA_inl o' x y).mp hy
        have hsp : BitCodec.encode
            (⟨⟨gTag, x⟩, y⟩ :
              Σ q : (Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
                ((fsPadIface ℓ Pt C encT W I).dom g).denote),
              (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) :=
          sessPrimAdd_encode_inl (W := W) ⟨.ptEnc, x⟩ y
        rw [hsp, List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy' _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [fsCovPrimCode, ptEncDomSer, cap]; omega)
  · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true } :=
      ⟨.inr (.inr symOp), ho⟩
    let gTag : (fsPadIface ℓ Pt C encT W I).Tag := .inl (.inl o')
    let cap := fsPrimAnsCap ℓ n (.sym symOp)
    let tCod := sessCodTy ℓ Pt (.sym symOp)
    have hadm : adm ℓ Pt tCod = true := by cases symOp <;> rfl
    have hfl : tyFlat tCod = true := by cases symOp <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases symOp <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) (.sym symOp)
    have hbits : ∀ x, (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp).bits x =
        BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_add W w regQ_ge13 (.sym symOp) rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
          ((fsPadIface ℓ Pt C encT W I).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT W I).Tag,
          ((fsPadIface ℓ Pt C encT W I).dom g).denote)) =
        some (⟨gTag, x⟩, []) := by
      intro x
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []
      simp only [List.append_nil] at hd
      rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) I) hI (.inl o') x
    have hraw := queryPrimOKN_atTag
      (O := atomicFsOps ℓ Pt C encT) (I := fsPadIface ℓ Pt C encT W I)
      (A := A) (A₀ := padWireAnsA hI cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp).bits x) ∧
        n0 = ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp).bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16)
      (L := fun x =>
        ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp).bits x).length + cap)
      hw0 gTag
      (fun x y => (hA_inl o' x y).trans (by cases symOp <;> exact Iff.rfl))
      (nwSerCode_length (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp) regX)
      (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        nwSer_serFOK hw0 regQ_ge13 (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp)
          RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_pad_ok (hcap (.sym symOp)) hSplitW hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs,
             valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap (.sym symOp)) (hbs ▸ hle)),
             by omega⟩)
          hblk)
      (fun x y hy => by
        have hy' := (hA_inl o' x y).mp hy
        have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) :=
          (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc (.sym symOp) y)
        exact ⟨(instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y),
          ⟨hlay.symm, hy'⟩, sessPrimAdd_sym_encode W hI symOp ho x y⟩)
      (fun x y hy => by
        have hy' := (hA_inl o' x y).mp hy
        have hsp := sessPrimAdd_sym_encode W hI symOp ho x y
        rw [hsp, List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy' _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [fsCovPrimCode, symOpDomSer, cap]; omega)

/-- Shared `PrimOKC` proof for `fsCovPrimCode` on `fsCoinPadIfaceR` (`pre = []`)! -/
private theorem fsCovPrimCode_ok_coin {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true }) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    PrimOKC (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsCoinPadA ℓ Pt C encT w hw0 n)
      (fsCovPrimCode ℓ Pt w hw0 n [] o).1 (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
      (fun _ => Comp.query (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (fsCoinPadIfaceR ℓ Pt C encT w hw0).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) := by
  intro instDom instPair
  let B := fsCoinBijR ℓ Pt C encT w hw0
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt).Domain := lawful_sessPrimDomain ℓ Pt hPtL
  rcases o with ⟨op, ho⟩
  rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
      ⟨.inr (.inl .ptEncPk), ho⟩
    let gTag : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag := .inl (.inl o')
    let cap := fsPrimAnsCap ℓ n .ptEnc
    let tCod := sessCodTy ℓ Pt .ptEnc
    let hnt := adm_noTbl tCod rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) .ptEnc
    have hbits : ∀ x, (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x =
        BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)) =
        some (⟨gTag, x⟩, []) :=
      fun x => by
        simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    have hraw := queryPrimOKN_atTag
      (O := atomicFsOps ℓ Pt C encT) (I := fsCoinPadIfaceR ℓ Pt C encT w hw0)
      (A := fsCoinPadA ℓ Pt C encT w hw0 n) (A₀ := coinWireAnsA hw0 cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x) ∧
        n0 = ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16)
      (L := fun x => ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x).length + cap)
      hw0 gTag
      (fun _ _ => Iff.rfl)
      (nwSerCode_length (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) regX)
      (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        nwSer_serFOK hw0 regQ_ge13 (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
          RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_coin_ok hw0 (hcap .ptEnc) RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod rfl rfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap .ptEnc) (hbs ▸ hle)), by omega⟩)
          hblk)
      (fun _ y hy => by
        have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) :=
          (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc .ptEnc y)
        exact ⟨(instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y),
          ⟨hlay.symm, hy⟩, rfl⟩)
      (fun x y hy => by
        change (BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
          ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x).length + cap
        rw [List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [fsCovPrimCode, ptEncDomSer, cap]; omega)
  · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
      ⟨.inr (.inr symOp), ho⟩
    let gTag : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag := .inl (.inl o')
    let cap := fsPrimAnsCap ℓ n (.sym symOp)
    let tCod := sessCodTy ℓ Pt (.sym symOp)
    have hadm : adm ℓ Pt tCod = true := by cases symOp <;> rfl
    have hfl : tyFlat tCod = true := by cases symOp <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases symOp <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := sessCod_flatDesConst_le (ℓ := ℓ) (Pt := Pt) (.sym symOp)
    have hbits : ∀ x, (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x =
        BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
          ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)) =
        some (⟨gTag, x⟩, []) :=
      fun x => by
        simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    have hraw := queryPrimOKN_atTag
      (O := atomicFsOps ℓ Pt C encT) (I := fsCoinPadIfaceR ℓ Pt C encT w hw0)
      (A := fsCoinPadA ℓ Pt C encT w hw0 n) (A₀ := coinWireAnsA hw0 cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x) ∧
        n0 = ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16)
      (L := fun x =>
        ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x).length + cap)
      hw0 gTag
      (fun _ _ => by cases symOp <;> exact Iff.rfl)
      (nwSerCode_length (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp) regX)
      (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        nwSer_serFOK hw0 regQ_ge13 (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp)
          RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_coin_ok hw0 (hcap (.sym symOp)) RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs,
             valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap (.sym symOp)) (hbs ▸ hle)),
             by omega⟩)
          hblk)
      (fun _ y hy => by
        have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) :=
          (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc (.sym symOp) y)
        refine ⟨(instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y),
          ⟨hlay.symm, hy⟩, ?_⟩
        cases symOp <;> rfl)
      (fun x y hy => by
        have hsp : BitCodec.encode
            (⟨⟨gTag, x⟩, y⟩ :
              Σ q : (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
                ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote),
              (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
          cases symOp <;> rfl
        rw [hsp, List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [fsCovPrimCode, symOpDomSer, cap]; omega)

/-! ### `layEnc` bridges & `ValFitsW` consequences for the 5 FS `AnsPred`s -/

theorem fsaeadPub_ans_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadPubTargetIface ℓ Pt).cod g₀).denote) :
    let hnt := adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀) hnt) y =
      (OracleRangeCodec.codec (G := FsPubG Pt ℓ)
        ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode
        ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x y) := by
  intro hnt
  rw [sLayPt_layEnc_eq_sLay]
  cases g₀ with
  | tr => exact sLay_opt_map_layEnc _ lctOfV (sLay_lct_layEnc _) y
  | ch => exact sLay_opt_map_layEnc _ lctOfV (sLay_lct_layEnc _) y
  | cs => exact sLay_opt_map_layEnc _ fsSendStOfV (sLay_fsSendSt_layEnc _) y
  | cr =>
      refine sLay_opt_map_layEnc (msgT := .prod fsSendStT fsRecvStT) _
        (fun (p : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
          (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => (fsSendStOfV p.1, fsRecvStOfV p.2))
        ?_ y
      rintro ⟨ss, rs⟩
      change layEnc (aEnc ℓ Pt)
          ((sLay ℓ Pt fsSendStT _).prod (sLay ℓ Pt fsRecvStT _)) (ss, rs) =
        BitCodec.encode (fsSendStOfV ss) ++ BitCodec.encode (fsRecvStOfV rs)
      rw [layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]
  | dl => exact sLay_opt_map_layEnc _ (fsRrDec id) (sLay_fsRr_layEnc _ id (sLay_layEnc PlainT _)) y
  | ij => exact sLay_opt_map_layEnc _ (fsRrDec id) (sLay_fsRr_layEnc _ id (sLay_layEnc PlainT _)) y

theorem slotOtcca_ans_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (g₀ : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g₀).denote)
    (y : ((slotOtccaTargetIface ℓ Pt).cod g₀).denote) :
    let hnt := adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀) hnt) y =
      (OracleRangeCodec.codec (G := SlotG Pt ℓ)
        ((slotOtccaWireBij ℓ Pt).toQ g₀ x)).encode
        ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y) := by
  intro hnt
  rw [sLayPt_layEnc_eq_sLay]
  cases g₀ with
  | enc => exact sLay_opt_map_layEnc _ wireSaltCtOfV (sLay_wireSaltCt_layEnc _) y
  | dec => exact sLay_layEnc (.opt PlainT) _ y

theorem saltPrf_ans_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (g₀ : (saltPrfTargetIface ℓ Pt).Tag) (x : ((saltPrfTargetIface ℓ Pt).dom g₀).denote)
    (y : ((saltPrfTargetIface ℓ Pt).cod g₀).denote) :
    let hnt := adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt))
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((saltPrfTargetIface ℓ Pt).cod g₀) hnt) y =
      (OracleRangeCodec.codec (G := SaltPrfG)
        ((saltPrfWireBij ℓ Pt).toQ g₀ x)).encode
        ((saltPrfWireBij ℓ Pt).ansFwd g₀ x y) := by
  intro hnt
  rw [sLayPt_layEnc_eq_sLay]
  exact sLay_layEnc derivedMsgKeysT _ y

theorem wireOtcca_ans_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (g₀ : OTCCATag) (x : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote)
    (y : ((wireOtccaTargetIface ℓ Pt).cod g₀).denote) :
    let hnt := adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((wireOtccaTargetIface ℓ Pt).cod g₀) hnt) y =
      (OracleRangeCodec.codec (G := WireG ℓ)
        ((wireOtccaSurj ℓ Pt).toQ g₀ x)).encode
        ((wireOtccaSurj ℓ Pt).ansFwd g₀ x y) := by
  intro hnt
  rw [sLayPt_layEnc_eq_sLay]
  cases g₀ with
  | enc => exact sLay_layEnc (.opt (.prod (B 32) U64)) _ y
  | dec =>
      refine sLay_opt_map_layEnc (msgT := .prod wireSignalHdrT (B 32)) _
        (fun (p : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote ×
          (B 32 : Ty (atomicSig ℓ Pt)).denote) => (wireSignalHdrOfV p.1, p.2))
        ?_ y
      rintro ⟨h, m⟩
      change layEnc (aEnc ℓ Pt)
          ((sLay ℓ Pt wireSignalHdrT _).prod (sLay ℓ Pt (B 32) _)) (h, m) =
        BitCodec.encode (wireSignalHdrOfV h) ++ BitCodec.encode m
      rw [layEnc_prod, sLay_wireSignalHdr_layEnc _ h, sLay_layEnc (B 32) _ m]

theorem valFitsW_of_fsPubPadA {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)).Tag)
    (x : ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)).cod g).denote)
    (hy : fsPubPadA ℓ Pt C encT w hw n q g x y) :
    ValFitsW w (aEnc ℓ Pt)
      ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)).cod g) y := by
  rcases g with (o | ⟨_, hs⟩ | _) | _
  · exact valFitsW_of_fsCovPrimAns hcapP o y hy
  · exact nomatch hs
  · exact hy.2.2
  · exact hy.elim

theorem valFitsW_of_fsSlotPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀))
    (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).Tag)
    (x : ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).cod g).denote)
    (hy : fsSlotPadA ℓ Pt C encT w hw n g x y) :
    ValFitsW w (aEnc ℓ Pt)
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).cod g) y := by
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact valFitsW_of_fsCovPrimAns hcapP o y hy
  · exact nomatch hs
  · have hno : layNoNatTag (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) = true := by cases g₀ <;> rfl
    exact valFitsW_of_layNoNatTag _ hno y (fits_mono (hcapS g₀) hy)
  · exact hy.elim

theorem valFitsW_of_fsSaltPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w} (hw64 : 64 ≤ w)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (g : (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)).Tag)
    (x : ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)).cod g).denote)
    (hy : fsSaltPadA ℓ Pt C encT w hw n g x y) :
    ValFitsW w (aEnc ℓ Pt)
      ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)).cod g) y := by
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact valFitsW_of_fsCovPrimAns hcapP o y hy
  · exact nomatch hs
  · have h2048 : Fits w 2048 :=
      lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
    exact valFitsW_of_layNoNatTag _ (by rfl) y (fits_mono h2048 hy)
  · exact hy.elim

theorem valFitsW_of_fsWirePadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀))
    (g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).Tag)
    (x : ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).cod g).denote)
    (hy : fsWirePadA ℓ Pt C encT w hw n g x y) :
    ValFitsW w (aEnc ℓ Pt)
      ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).cod g) y := by
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact valFitsW_of_fsCovPrimAns hcapP o y hy
  · exact nomatch hs
  · have hno : layNoNatTag (sLayPt ℓ Pt ((wireOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) = true := by cases g₀ <;> rfl
    exact valFitsW_of_layNoNatTag _ hno y (fits_mono (hcapW g₀) hy)
  · exact hy.elim

theorem valFitsW_of_fsCoinPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (g : (fsCoinPadIfaceR ℓ Pt C encT w hw).Tag)
    (x : ((fsCoinPadIfaceR ℓ Pt C encT w hw).dom g).denote)
    (y : ((fsCoinPadIfaceR ℓ Pt C encT w hw).cod g).denote)
    (hy : fsCoinPadA ℓ Pt C encT w hw n g x y) :
    ValFitsW w (aEnc ℓ Pt) ((fsCoinPadIfaceR ℓ Pt C encT w hw).cod g) y := by
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact valFitsW_of_fsCovPrimAns hcapP o y hy
  · exact nomatch hs
  · exact nomatch g₀
  · exact hy.elim

/-! ### Closed `QueryCodeOKOn` / `QueryCodeOKAt` for all 5 `FsCodeDefs` `QueryCode` tables -/

theorem fsaeadPubQC_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    QueryCodeOKOn (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsPubPadA ℓ Pt C encT w hw0 n q) 35 (fun g => g.isLeft = true)
      (fsaeadPubQC ℓ Pt C encT w hw0 n q) := by
  intro instDom instPair
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsPubG Pt ℓ) hPtL (lawful_fsPubG_domain Pt ℓ hPtL)
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_ok_adv fsPubG_sigma_split hI hw0 hw hw192 hPtL
      (lawful_fsPubG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) o
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
        (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let cap := fsPubAnsCap ℓ q g₀
    let tCod := (fsaeadPubTargetIface ℓ Pt).cod g₀
    let hadm := fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    let hnt := adm_noTbl tCod hadm
    have hcap58 : Fits w (2 ^ 58 - 1) :=
      lt_of_lt_of_le (by decide : 2 ^ 58 - 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote)) =
        some (⟨gTag, x⟩, []) := by
      intro x
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []
      simp only [List.append_nil] at hd
      rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_inr
        (padPrimBij ℓ Pt (FsPubG Pt ℓ) (fsCovAdv ℓ Pt C encT (FsPubG Pt ℓ))
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))
        hI g₀ x ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x)
    have hA₀_iff : ∀ x y, padWireAnsA hI cap gTag x y ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap := by
      intro x y
      change ((OracleRangeCodec.codec (G := FsPubG Pt ℓ)
          ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode
          ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ cap ↔ _
      rw [← fsaeadPub_ans_layEnc g₀ x y]
    have hraw := queryPrimOKN_clamp
      (O := atomicFsOps ℓ Pt C encT)
      (I := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0))
      (A := fsPubPadA ℓ Pt C encT w hw0 n q) (A₀ := padWireAnsA hI cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x => ws = packBits w (S0.bits x) ∧ n0 = (S0.bits x).length)
      (In := fun bs v => bs.length ≤ cap ∧
        ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y ∧
          Fits w bs.length ∧ v = clampNat (2 ^ 58 - 1) tCod hnt y)
      (tD := fun _ => ndesTD (sLayPt ℓ Pt tCod hnt) w cap)
      (L := fun x => (S0.bits x).length + cap)
      hw0 gTag
      (fun _ y => clampNat (2 ^ 58 - 1) tCod hnt y)
      (fun x y ⟨hle, hnat, _⟩ =>
        ⟨(hA₀_iff x y).mpr hle,
         clampNat_eq_self (capNat := 2 ^ 58 - 1) tCod hnt y (by simpa using hnat)⟩)
      (fun x y hy₀ => by
        have hle := (hA₀_iff x y).mp hy₀
        have hcl_le :=
          layEnc_clampNat_length_le (ℓ := ℓ) (Pt := Pt) (capNat := 2 ^ 58 - 1) tCod hnt y
        refine ⟨le_trans hcl_le hle,
          by have h58 : (2 ^ 58 - 1) + 1 = 2 ^ 58 := by decide
             have hn := natLeavesLt_clampNat (2 ^ 58 - 1) tCod hnt y
             rwa [h58] at hn,
          valFitsW_clampNat hcap58 tCod hnt y (fits_mono (hcapPub g₀) hle)⟩)
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o1 hb regX hblk)
      (fun n0 ws x ⟨hws, hn0⟩ => by
        have hb : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
          fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
        rw [hb] at hws hn0
        exact ⟨hws, hn0⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_pad_ok (hcapPub g₀) fsPubG_sigma_split hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        desFOKN_mono_tD
          (fun pre bs v ⟨_, hy⟩ =>
            sLayPt_desFOKN_clamp hw0 hcap58 hPt tCod hadm RAMMacros.none p o1 hb hblk pre bs v hy)
          (fun bs _ ⟨hle, _⟩ => ndesTD_mono (sLayPt ℓ Pt tCod hnt) w hle))
      (fun x y hy₀ => by
        have hle := (hA₀_iff x y).mp hy₀
        have hlay := fsaeadPub_ans_layEnc g₀ x y
        refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y,
          ⟨hle, y, rfl, fits_mono (hcapPub g₀) hle, rfl⟩, ?_⟩
        have hsp := padWire_pair_split fsPubG_sigma_split hI gTag x y
        change B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ =
          B.domCodec.encode ⟨gTag, x⟩ ++ _
        rw [hsp]
        exact congrArg (B.domCodec.encode ⟨gTag, x⟩ ++ ·) hlay.symm)
      (fun x y hy₀ => by
        have hsp := padWire_pair_split fsPubG_sigma_split hI gTag x y
        have hb : S0.bits x = B.domCodec.encode ⟨gTag, x⟩ :=
          fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
        change (B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩).length ≤
          (S0.bits x).length + cap
        rw [hsp, List.length_append, ← hb]
        exact Nat.add_le_add_left hy₀ _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [fsaeadPubQC, S0, cap, tCod, hadm, hnt]; omega)
  · exact Bool.noConfusion hU

theorem slotOtccaQC_ok {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    QueryCodeOKOn (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsSlotPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
      (slotOtccaQC ℓ Pt C encT w hw0 n) := by
  intro instDom instPair
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (SlotG Pt ℓ) hPtL (lawful_slotG_domain Pt ℓ hPtL)
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_ok_adv slotG_sigma_split hI hw0 hw hw192 hPtL
      (lawful_slotG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) o
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    let S0 := slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let cap := fsSlotAnsCap ℓ g₀
    let tCod := (slotOtccaTargetIface ℓ Pt).cod g₀
    let hadm := slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    have hfl : tyFlat tCod = true := by cases g₀ <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases g₀ <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by
      cases g₀ <;>
        (dsimp only [tCod, slotOtccaTargetIface, flatDesConst, PlainT, B, U64,
          ReductionDsl.wireSaltCtT]
         omega)
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
          (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote)) =
        some (⟨gTag, x⟩, []) := by
      intro x
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []
      simp only [List.append_nil] at hd
      rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_inr
        (padPrimBij ℓ Pt (SlotG Pt ℓ) (fsCovAdv ℓ Pt C encT (SlotG Pt ℓ))
          (slotOtccaTargetIfaceR ℓ Pt w hw0))
        hI g₀ x ((slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x)
    have hAg : ∀ x y, fsSlotPadA ℓ Pt C encT w hw0 n gTag x y ↔
        padWireAnsA hI cap gTag x y := by
      intro x y
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap ↔
        ((OracleRangeCodec.codec (G := SlotG Pt ℓ)
          ((slotOtccaWireBij ℓ Pt).toQ g₀ x)).encode
          ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ cap
      rw [slotOtcca_ans_layEnc g₀ x y]
    have hraw := queryPrimOKN_atTag
      (O := atomicFsOps ℓ Pt C encT)
      (I := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (A := fsSlotPadA ℓ Pt C encT w hw0 n) (A₀ := padWireAnsA hI cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x => ws = packBits w (S0.bits x) ∧ n0 = (S0.bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16)
      (L := fun x => (S0.bits x).length + cap)
      hw0 gTag hAg
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o1 hb regX hblk)
      (fun n0 ws x ⟨hws, hn0⟩ => by
        have hb : S0.bits x = BitCodec.encode (B.toQ gTag x) :=
          slotOtccaChalSer_bits_inr w regQ_ge13 g₀ x
        rw [hb] at hws hn0
        exact ⟨hws, hn0⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_pad_ok (hcapS g₀) slotG_sigma_split hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcapS g₀) (hbs ▸ hle)), by omega⟩)
          hblk)
      (fun x y hy => by
        have hlay := slotOtcca_ans_layEnc g₀ x y
        have hsp := padWire_pair_split slotG_sigma_split hI gTag x y
        refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨rfl, hy⟩, ?_⟩
        change B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ =
          B.domCodec.encode ⟨gTag, x⟩ ++ _
        rw [hsp]
        exact congrArg (B.domCodec.encode ⟨gTag, x⟩ ++ ·) hlay.symm)
      (fun x y hy => by
        have hy₀ := (hAg x y).mp hy
        have hsp := padWire_pair_split slotG_sigma_split hI gTag x y
        have hb : S0.bits x = B.domCodec.encode ⟨gTag, x⟩ :=
          slotOtccaChalSer_bits_inr w regQ_ge13 g₀ x
        change (B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩).length ≤
          (S0.bits x).length + cap
        rw [hsp, List.length_append, ← hb]
        exact Nat.add_le_add_left hy₀ _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [slotOtccaQC, S0, cap]; omega)
  · exact Bool.noConfusion hU

theorem saltPrfQC_ok {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    QueryCodeOKOn (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsSaltPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
      (saltPrfQC ℓ Pt C encT w hw0 n) := by
  intro instDom instPair
  let hI := saltPrfWireSurjR ℓ Pt w hw0
  let B := fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + SaltPrfG).Domain :=
    lawful_primAdd_domain ℓ Pt SaltPrfG hPtL lawful_saltPrfG_domain
  have h2048 : Fits w 2048 :=
    lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_ok_adv saltPrfG_sigma_split hI hw0 hw hw192 hPtL lawful_saltPrfG_domain
      hPt hcapP (fun _ _ _ => Iff.rfl) o
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT SaltPrfG
        (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    let S0 := saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
    let tCod := (saltPrfTargetIface ℓ Pt).cod g₀
    let hadm := saltPrfCod_adm (ℓ := ℓ) (Pt := Pt)
    let hnt := adm_noTbl tCod hadm
    have hfc : flatDesConst tCod ≤ 1024 := by
      dsimp only [tCod, saltPrfTargetIface, derivedMsgKeysT, flatDesConst, B, BV256]
      omega
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)).dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : (fsPadIface ℓ Pt C encT SaltPrfG
          (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag,
          ((fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)).dom g).denote)) =
        some (⟨gTag, x⟩, []) := by
      intro x
      show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + SaltPrfG).Domain)
          (BitCodec.encode (B.toQ gTag x))).map (fun p => (B.ofQ p.1, p.2)) = _
      have hd := hDomL (B.toQ gTag x) []
      simp only [List.append_nil] at hd
      rw [hd]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      exact sLiftOfQ_toQ_inr
        (padPrimBij ℓ Pt SaltPrfG (fsCovAdv ℓ Pt C encT SaltPrfG)
          (saltPrfTargetIfaceR ℓ Pt w hw0))
        hI g₀ x ((saltPrfWireBij ℓ Pt).ofQ_toQ g₀ x)
    have hAg : ∀ x y, fsSaltPadA ℓ Pt C encT w hw0 n gTag x y ↔
        padWireAnsA hI 2048 gTag x y := by
      intro x y
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ 2048 ↔
        ((OracleRangeCodec.codec (G := SaltPrfG)
          ((saltPrfWireBij ℓ Pt).toQ g₀ x)).encode
          ((saltPrfWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ 2048
      rw [saltPrf_ans_layEnc g₀ x y]
    have hraw := queryPrimOKN_atTag
      (O := atomicFsOps ℓ Pt C encT)
      (I := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0))
      (A := fsSaltPadA ℓ Pt C encT w hw0 n) (A₀ := padWireAnsA hI 2048)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x => ws = packBits w (S0.bits x) ∧ n0 = (S0.bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ 2048)
      (tD := fun _ => 66 * 2048 + 2 ^ 16)
      (L := fun x => (S0.bits x).length + 2048)
      hw0 gTag hAg
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length 2048)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o1 hb regX hblk)
      (fun n0 ws x ⟨hws, hn0⟩ => by
        cases g₀
        have hb : S0.bits x = BitCodec.encode (B.toQ (.inl (.inr (.inr ()))) x) :=
          saltPrfChalSer_bits_inr w regQ_ge13 x
        rw [hb] at hws hn0
        exact ⟨hws, hn0⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_pad_ok h2048 saltPrfG_sigma_split hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm (by rfl) RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * 2048 + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ 2048)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ (by rfl) v (fits_mono h2048 (hbs ▸ hle)), by omega⟩)
          hblk)
      (fun x y hy => by
        have hlay := saltPrf_ans_layEnc g₀ x y
        have hsp := padWire_pair_split saltPrfG_sigma_split hI gTag x y
        refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨rfl, hy⟩, ?_⟩
        change B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ =
          B.domCodec.encode ⟨gTag, x⟩ ++ _
        rw [hsp]
        exact congrArg (B.domCodec.encode ⟨gTag, x⟩ ++ ·) hlay.symm)
      (fun x y hy => by
        cases g₀
        have hy₀ := (hAg x y).mp hy
        have hsp := padWire_pair_split saltPrfG_sigma_split hI (.inl (.inr (.inr ()))) x y
        have hb : S0.bits x = B.domCodec.encode ⟨.inl (.inr (.inr ())), x⟩ :=
          saltPrfChalSer_bits_inr w regQ_ge13 x
        change (B.pairCodec.encode ⟨⟨.inl (.inr (.inr ())), x⟩, y⟩).length ≤
          (S0.bits x).length + 2048
        rw [hsp, List.length_append, ← hb]
        exact Nat.add_le_add_left hy₀ _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    exact PrimOKC.mono_time hraw (fun x => by dsimp only [saltPrfQC, S0]; omega)
  · exact Bool.noConfusion hU

theorem fsCoinQC_ok {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    QueryCodeOKOn (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsCoinPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
      (fsCoinQC ℓ Pt C encT w hw0 n) := by
  intro instDom instPair
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_ok_coin hw0 hw hw192 hPtL hPt hcapP o
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

theorem wireOtccaQC_okAt {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    QueryCodeOKAt (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
      (fsWirePadA ℓ Pt C encT w hw0 n) 35
      (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
      (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  intro instDom instPair
  let hI := wireOtccaSurjR ℓ Pt w hw0
  let Spad := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + WireG ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (WireG ℓ) hPtL (lawful_wireG_domain ℓ)
  rintro ((o | ⟨_, hs⟩ | g₀) | r)
  · exact PrimOKC.toOn _ (fsCovPrimCode_ok_adv wireG_sigma_split hI hw0 hw hw192 hPtL
      (lawful_wireG_domain ℓ) hPt hcapP (fun _ _ _ => Iff.rfl) o)
  · exact nomatch hs
  · let gTag : (fsPadIface ℓ Pt C encT (WireG ℓ)
        (wireOtccaTargetIfaceR ℓ Pt w hw0)).Tag := .inl (.inr (.inr g₀))
    let cap := fsWireAnsCap ℓ n g₀
    let tCod := (wireOtccaTargetIface ℓ Pt).cod g₀
    let hadm := wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    have hfl : tyFlat tCod = true := by cases g₀ <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases g₀ <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by
      cases g₀ <;>
        (dsimp only [tCod, wireOtccaTargetIface, wireSignalHdrT, flatDesConst, PlainT, B, U64,
          ReductionDsl.PK, ReductionDsl.U32]
         omega)
    have hAg : ∀ x y, fsWirePadA ℓ Pt C encT w hw0 n gTag x y ↔
        padWireAnsA hI cap gTag x y := by
      intro x y
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap ↔
        ((OracleRangeCodec.codec (G := WireG ℓ)
          ((wireOtccaSurj ℓ Pt).toQ g₀ x)).encode
          ((wireOtccaSurj ℓ Pt).ansFwd g₀ x y)).length ≤ cap
      rw [wireOtcca_ans_layEnc g₀ x y]
    have hEncLen : ∀ x : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote,
        (BitCodec.encode (Spad.toQ gTag x)).length =
          2 + 528 +
            match g₀, x with
            | .enc, (_, hm) =>
                ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                  (.prod wireSignalHdrT PlainT) (by rfl) [true]).bits hm).length
            | .dec, (_, wc) =>
                ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                  (.prod (B 32) U64) (by rfl) [true]).bits wc).length := by
      intro x
      change (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length = _
      rw [← wireOtccaChalNSer_bits ℓ Pt hw0 g₀ x]
      cases g₀ <;> rcases x with ⟨ad, rest⟩
      · dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66]
        simp only [List.length_append, List.length_cons, List.length_nil, vector_bv8_length]
        omega
      · dsimp only [wireOtccaChalNSer, nserPrefixed, nserProd66]
        simp only [List.length_append, List.length_cons, List.length_nil, vector_bv8_length]
        omega
    have hraw := queryPrimOKN_atTag_on
      (O := atomicFsOps ℓ Pt C encT)
      (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0))
      (A := fsWirePadA ℓ Pt C encT w hw0 n) (A₀ := padWireAnsA hI cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)) ∧
        n0 = (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tS := wireOtccaChalTSer ℓ w Pt g₀)
      (tD := fun _ => 66 * cap + 2 ^ 16)
      (L := fun x => (BitCodec.encode (Spad.toQ gTag x)).length + cap)
      hw0 gTag
      (fun x => (True : Prop) ∧ lWireAd66 (C := C) (encT := encT) gTag x)
      hAg
      (wireOtccaChalSerCode_length ℓ Pt w g₀) (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        wireOtccaChalSerCode_serFOK (spec := wireSpec
          (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)))
          hw0 RAMMacros.none p g₀ o1 hb hblk)
      (fun _ _ _ _ hO => hO)
      (fun x ⟨_, hgx⟩ => lWireAd66_decode_encode (C := C) (encT := encT) hDomL gTag x hgx)
      (fun p o1 hblk => pqLenGuardBlk_pad_ok (hcapW g₀) wireG_sigma_split hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcapW g₀) (hbs ▸ hle)), by omega⟩)
          hblk)
      (fun x y hy => by
        have hlay := wireOtcca_ans_layEnc g₀ x y
        have hsp := padWire_pair_split wireG_sigma_split hI gTag x y
        refine ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨rfl, hy⟩, ?_⟩
        change Spad.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ =
          Spad.domCodec.encode ⟨gTag, x⟩ ++ _
        rw [hsp]
        exact congrArg (Spad.domCodec.encode ⟨gTag, x⟩ ++ ·) hlay.symm)
      (fun x y hy => by
        have hy₀ := (hAg x y).mp hy
        have hsp := padWire_pair_split wireG_sigma_split hI gTag x y
        change (Spad.pairCodec.encode ⟨⟨gTag, x⟩, y⟩).length ≤
          (BitCodec.encode (Spad.toQ gTag x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hy₀ _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    have hraw' : PrimOKCOn (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt)
        (fsWirePadA ℓ Pt C encT w hw0 n)
        ((wireOtccaQC ℓ Pt C encT w hw0 n).gQ gTag)
        ((wireOtccaQC ℓ Pt C encT w hw0 n).lQ gTag) 1
        (fun x => (gTag.isLeft = true) ∧ lWireAd66 (C := C) (encT := encT) gTag x)
        (fun _ => Comp.query gTag (.var .zero))
        (fun x => 35 * (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)).qCost gTag +
          (2 * wireOtccaChalTSer ℓ w Pt g₀ x +
            ((BitCodec.encode (Spad.toQ gTag x)).length + cap) + 4 + (66 * cap + 2 ^ 16) + 12)) :=
      ⟨hraw.1, fun Δ => by
        obtain ⟨tm, htm, hok⟩ := hraw.2 Δ
        exact ⟨tm, fun x ρ' => le_trans (htm x ρ') (Nat.le_add_left _ _),
          fun p offs dst room o1 hr hblk x ρ' ⟨_, hgx⟩ hb =>
            hok p offs dst room o1 hr hblk x ρ' ⟨trivial, hgx⟩ hb⟩⟩
    refine PrimOKCOn.mono_time hraw' (fun x => ?_)
    rw [hEncLen x]
    cases g₀ <;> rcases x with ⟨_, _⟩ <;> dsimp only [wireOtccaChalTSer, wireOtccaQC, gTag, cap] <;>
      omega
  · refine ⟨fun _ _ _ => rfl, fun Δ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _, ?_⟩⟩
    intro _ _ _ _ _ _ _ _ _ ⟨h1, _⟩ _
    exact Bool.noConfusion h1

/-! ### `ExtOKOn (fun _ => False)` and closed `RedGenOK1 35` / `RedGenOK 35` for all 9 fields -/

theorem fsEMF_extOKOn_false (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) {w B : ℕ} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (sigParseTbl : InlineTbl (atomicPureOps ℓ Pt)) (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w M enc B (fsEMF ℓ Pt C encT w sigParseTbl) := by
  have h0 := loopBase_extOKOn (O := atomicFsOps ℓ Pt C encT) (w := w) (M := M) (enc := enc) hB
  exact
    { findB_ok := h0.findB_ok
      anyB_ok := h0.anyB_ok
      mapB_ok := h0.mapB_ok
      foldrB_ok := h0.foldrB_ok
      op_ok := fun _ _ _ _ _ _ h _ => h.elim }

theorem fsEMF0_extOKOn_false (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) {w B : ℕ} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w M enc B (fsEMF0 ℓ Pt C encT w) := by
  have h0 := loopBase_extOKOn (O := atomicFsOps ℓ Pt C encT) (w := w) (M := M) (enc := enc) hB
  exact
    { findB_ok := h0.findB_ok
      anyB_ok := h0.anyB_ok
      mapB_ok := h0.mapB_ok
      foldrB_ok := h0.foldrB_ok
      op_ok := fun _ _ _ _ _ _ h _ => h.elim }

private theorem bindQueryVar0_and {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} {U₀ : I.Tag → Prop} {U : (g : I.Tag) → (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} :
    BindQueryVar0 A U c k → QueriesIn U₀ k → BindQueryVar0 A (fun g x => U₀ g ∧ U g x) c k
  | .mk g c hc_Q, hQk => .mk g c fun ρ x hx => ⟨hQk, hc_Q ρ x hx⟩

private theorem compSafeAt_and_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A : AnsPred I} {U₀ : I.Tag → Prop} {U : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompSafeAt A U c → QueriesIn U₀ c → CompSafeAt A (fun g x => U₀ g ∧ U g x) c
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ e, hS, hQ => fun ρ => ⟨hQ, hS ρ⟩
  | _, _, .bind c k, hS, hQ => by
      rcases hS with ⟨hSc, hSk | hBQ⟩
      · exact ⟨compSafeAt_and_queriesIn c hSc hQ.1, Or.inl (compSafeAt_and_queriesIn k hSk hQ.2)⟩
      · exact ⟨compSafeAt_and_queriesIn c hSc hQ.1, Or.inr (bindQueryVar0_and hBQ hQ.2)⟩
  | _, _, .ite _ c d, hS, hQ =>
      ⟨compSafeAt_and_queriesIn c hS.1 hQ.1, compSafeAt_and_queriesIn d hS.2 hQ.2⟩
  | _, _, .caseOpt _ n s, hS, hQ =>
      ⟨compSafeAt_and_queriesIn n hS.1 hQ.1, compSafeAt_and_queriesIn s hS.2 hQ.2⟩
  | _, _, .caseSum _ l r, hS, hQ =>
      ⟨compSafeAt_and_queriesIn l hS.1 hQ.1, compSafeAt_and_queriesIn r hS.2 hQ.2⟩
  | _, _, .iter _ _ b, hS, hQ => compSafeAt_and_queriesIn b hS hQ
  | _, _, .findM _ _ p, hS, hQ => compSafeAt_and_queriesIn p hS hQ
  | _, _, .anyM _ _ p, hS, hQ => compSafeAt_and_queriesIn p hS hQ
  | _, _, .mapM _ _ f, hS, hQ => compSafeAt_and_queriesIn f hS hQ
  | _, _, .consumeFirstM _ _ p _, hS, hQ => compSafeAt_and_queriesIn p hS hQ
  | _, _, .foldM _ _ _ f, hS, hQ => compSafeAt_and_queriesIn f hS hQ

theorem redQueriesIn_liftRestRed_isLeft {S : Sig} {O : Ops S}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ}
    {I : Iface S T} (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (Rt : RestQ S T') {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    RedQueriesIn
      (fun (g : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I Emb tbl stbl) Rt).Tag) =>
        g.isLeft = true)
      (liftRestRed I Emb tbl stbl Rt R) :=
  redQueriesIn_inlRed _ Rt _
    ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩

theorem redQueriesIn2_liftRestRed2_isLeft {S : Sig} {O : Ops S}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ}
    {I : Iface S T} (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (Rt : RestQ S T') {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    RedQueriesIn2
      (fun (g : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I Emb tbl stbl) Rt).Tag) =>
        g.isLeft = true)
      (liftRestRed2 I Emb tbl stbl Rt R) :=
  redQueriesIn2_inlRed2 _ Rt _
    ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩

theorem fsPure_extOK35 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 64 ≤ w) :
    ExtOKOn (fun o => Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB o = true)
      w RAMMacros.none (aEnc ℓ Pt) 35
      (Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE
        ((Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w).orElse
          (atomicSignalMsgParseTbl ℓ Pt w))) := by
  rw [← sEnc_eq_aEnc]
  exact fsPureMFTbl_extOKOn ℓ Pt w 35 hw (by omega) RAMMacros.none
    (atomicSignalMsgParseTbl ℓ Pt w)
    (atomicSignalMsgParseTbl_OK ℓ Pt w 35 hw)
    (atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w)

theorem pubRed_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).pubRed)) := by
  intro instDom instPair
  refine sumInl_gen_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsAdvSampCode_ok35 ℓ Pt C encT (FsPubG Pt ℓ) hw _ rfl)
    (fsaeadPubQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapPub)
    (concreteCompMapCfmCode_ok (by omega))
    (pubRedR_ops C encT (idsOf idA idB) hw0 (fsQ q))
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem slotSaltRed_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotSaltRed m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotSaltRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).slotSaltRed m))) := by
  intro instDom instPair
  refine sumInl_gen_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapS)
    (concreteCompMapCfmCode_ok (by omega))
    (slotSaltRedR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem slotWireRed_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotWireRed m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotWireRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).slotWireRed m))) := by
  intro instDom instPair
  refine sumInl_gen_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapS)
    (concreteCompMapCfmCode_ok (by omega))
    (slotWireRedR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem lSaltRed_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lSaltRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lSaltRed.EC
      (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).lSaltRed)) := by
  intro instDom instPair
  refine sumInl_gen_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsAdvSampCode_ok35 ℓ Pt C encT SaltPrfG hw _ rfl)
    (saltPrfQC_ok C encT hw0 hw hw192 hPtL hPt hcapP)
    (concreteCompMapCfmCode_ok (by omega))
    (lSaltRedR_ops C encT (idsOf idA idB) hw0 (fsQ q))
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem lWireRed_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lWireRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lWireRed.EC
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).lWireRed)) := by
  intro instDom instPair
  have hO := lWireRedR_ops0 (ℓ := ℓ) C encT (idsOf idA idB) hw0 (fsQ q)
  obtain ⟨hS_i, hS_h, hS_f⟩ := lWireRedR_safeAt (C := C) (encT := encT) hw0 (idsOf idA idB) (fsQ q)
    (fsWirePadA ℓ Pt C encT w hw0 n)
  have hQ := redQueriesIn_liftRestRed_isLeft
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))
    (padRestL ℓ Pt (WireG ℓ) fsCov)
    (reSampR (fsSampFn ℓ Pt w hw0)
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).lWireRed)
  have hExpr : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), ExprOps fsOpB0 e →
        Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
          (Computational.Proofs.WordRAM.Compile.ExprCompile.compileExpr w
            (fsEMF0 ℓ Pt C encT w) e)
          (Computational.Proofs.WordRAM.Compile.ExprCompile.exprLen (fsEMF0 ℓ Pt C encT w) e)
          (Computational.Proofs.WordRAM.Compile.ExprCompile.exprReq (fsEMF0 ℓ Pt C encT w) e)
          (Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra (fsEMF0 ℓ Pt C encT w) e)
          e := fun e he => by
    rw [← sEnc_eq_aEnc]
    exact compileExpr_sumInl_okOn (O₂ := _) (M := RAMMacros.none) (enc := sEnc)
      (compEMF ℓ Pt w)
      (compEMF_extOKOn_opB ℓ Pt w 35 hw (by omega) RAMMacros.none) (by omega) (by omega) e he
  have hqc := wireOtccaQC_okAt C encT hw0 hw hw192 hPtL hPt hcapP hcapW
  have hmc := concreteCompMapCfmCode_ok (O := atomicFsOps ℓ Pt C encT)
    (w := w) (M := RAMMacros.none) (enc := aEnc ℓ Pt) (A := fsWirePadA ℓ Pt C encT w hw0 n)
    (B := 35) (by omega)
  exact
    { init := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr
        (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw _ rfl)
        hqc hmc (by omega) (compSafeAt_and_queriesIn _ hS_i hQ.init) hX hO.1
      handle := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr
        (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw _ rfl)
        hqc hmc (by omega) (compSafeAt_and_queriesIn _ hS_h hQ.handle) hX hO.2.1
      finish := fun hX => asmCompileComp_okOn_at _ _ _ _ _ hExpr
        (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hw _ rfl)
        hqc hmc (by omega) (compSafeAt_and_queriesIn _ hS_f hQ.finish) hX hO.2.2 }

theorem prgRedZero_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (m : ℕ) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    RedGenOK 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedZero m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedZero m).EC
      (fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).prgRedZero m))) := by
  intro instDom instPair
  refine sumInl_gen2_of_asmOn_ops _ _ _ _
    (fun (g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag) => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsCoinSampCode_ok35 ℓ Pt C encT hw _)
    (fsCoinQC_ok C encT hw0 hw hw192 hPtL hPt hcapP)
    (concreteCompMapCfmCode_ok (by omega))
    (prgRedZeroR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem prgRedAuth_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (m : ℕ) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    RedGenOK 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedAuth m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedAuth m).EC
      (fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).prgRedAuth m))) := by
  intro instDom instPair
  refine sumInl_gen2_of_asmOn_ops _ _ _ _
    (fun (g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag) => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsCoinSampCode_ok35 ℓ Pt C encT hw _)
    (fsCoinQC_ok C encT hw0 hw hw192 hPtL hPt hcapP)
    (concreteCompMapCfmCode_ok (by omega))
    (prgRedAuthR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem multiRed_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (la : Bool) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRed la).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRed la).EC
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).multiRed la))) := by
  intro instDom instPair
  refine sumInl_gen2_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapS)
    (concreteCompMapCfmCode_ok (by omega))
    (multiRedR_ops C encT (idsOf idA idB) hw0 (fsQ q) la)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem multiRedAuth_gen {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (la : Bool) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRedAuth la).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRedAuth la).EC
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).multiRedAuth la))) := by
  intro instDom instPair
  refine sumInl_gen2_of_asmOn_ops _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]
        exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL hPt hcapP hcapS)
    (concreteCompMapCfmCode_ok (by omega))
    (multiRedAuthR_ops C encT (idsOf idA idB) hw0 (fsQ q) la)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

end FsGenOK

/-! ## 4. Bit-exact 2-stage phase codecs (`cdPCN`, `resPCN`, `fin2PCN`, `prePCN`) & `NatCodecHoles2RBT` -/

section TwoStageNativeCodec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`chDone` codec obligation (`DesSerOKG`) for `cdPCN`**, transitioning `InvN … k` to `InvN … k'`
(`k' < k`, `k ≤ Q`) with unchanged state `s` and requiring only `Fits w (Hmax HB Δ Q + cc.tS)`. -/
theorem desSerOKG_cdN (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (cm : Comp O I [σ, Bt] Ot)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop) (dec : List Bool → Ot.denote)
    (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (hWH : Fits w (Hmax HB Δ Q + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), P_out v)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 4 + 2) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tS Ot P_out
      (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))) →
      Out bs' v → dec bs' = v) :
    DesSerOKG I w M enc A (cdPCN cc FB dst room xMax lB Bt Ot)
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ot) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) =>
        dec p.1 = o ∧ InvN w enc HB Δ Q σ k' p.2 s) := by
  set P := phaseProg (cdPCN cc FB dst room xMax lB Bt Ot) body with hPdef
  set lD := cc.desLen Bt with hlD
  set lS := cc.serLen Ot with hlS
  have h0 : BlockAt P 0 (cc.des Bt 0 ++ (stStoreCode FB ++ (body ++ (cdLoadCode dst ++
      (serPreCode ++ (cc.ser Ot (lD + 5 + lB + 4 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, cdPCN, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 5 + lB + 4) (by simp [cdLoadCode, finLoadCode])
  have hst : BlockAt P lD (stStoreCode FB) := h1.left
  have hld : BlockAt P (lD + 5 + lB) (cdLoadCode dst) := h3.left
  have hpre : BlockAt P (lD + 5 + lB + 4) serPreCode := h4.left
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ Q
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  set c0 := loadCfg w snap bs
  obtain ⟨gD, hD⟩ := hDes bs b hb
  have hP := desStore_spec w M enc P 0 lD FB HB cc.tD Bt bs b (by simpa using hD)
    (by simpa using hst) (fits_mono hFm (by omega))
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  have hDpre : DesPre w HB cc.tD bs c0 := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    exact fits_mono hWH (by omega)
  obtain ⟨_, hPpost, -⟩ := det_post hP (c := c0) rfl hDpre
  set cD := gD c0
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, _, f6, f7, f8⟩ :=
    desStore_facts w enc FB HB cc.tD Bt b c0 hPpost (by omega)
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]
    exact Repr_transfer w enc hagree (by omega) σ s _ hinv3
  have hframe : FramePre w enc (.cons s (.cons b .nil) : Env [σ, Bt]) [0, 1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons b .nil))
    rw [f1, f2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w enc _ _ _ σ s _ hs, Repr_valFitsW w enc _ _ _ Bt b _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  have hL1 := straight_spec (spec := wireSpec I) w M P (cdLoadCode dst) (lD + 5 + lB) hld
  have hlen4 : (cdLoadCode dst).length = 4 := rfl
  rw [hlen4] at hL1
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 5 + lB + 4) lS HB Hm cc.tS Ot P_out (fun _ => True) (fun _ _ => trivial) Out hpre hser
  let FDG : Ot.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc Ot HB dst room tB c1 v c' ∧
      v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil)))
  have hFD : ∀ v c', FrameDiscipline w enc Ot HB dst room tB c1 v c' →
      c'.data.regs regFp = FB ∧ c'.data.regs regHp ≤ HB + (Q - k' + 1) * Δ ∧
      SafeAll w (cdLoadCode dst) c' ∧
      Repr w enc HB ((execs (cdLoadCode dst) c').data.regs regHp)
        (execs (cdLoadCode dst) c').data.mem Ot v
        ((execs (cdLoadCode dst) c').data.regs regX) ∧
      Repr w enc HB (c'.data.regs regHp) c'.data.mem σ s (c'.data.mem FB) ∧
      HB ≤ c'.data.regs regHp := by
    intro v c' ⟨d1, d2, d3, d4, d5⟩
    have hpc1' : c1.data.regs regFp = FB := f1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := f2
    simp only [hpc1', hhc1] at d1 d2 d3 d4 d5
    obtain ⟨g1, _, g3, _, g5⟩ := cdLoadCode_exec dst c'
    have hFBm : c'.data.mem FB = c1.data.mem FB := d5 FB (by omega) (Or.inl (by omega))
    have hag1 : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    refine ⟨d1, by omega,
      cdLoadCode_safe w dst c' (fits_mono hFm (by omega)) (by rw [d1]; exact fits_mono hFm (by omega)),
      by rw [g1, g3, g5, d1]; exact d4,
      by rw [hFBm]; exact Repr_transfer w enc hag1 d2 σ s _ hs,
      by omega⟩
  have hSfx := det_seq_block (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).2.2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨_, hbound, -, hR1, _, hHB⟩ := hFD v c hvD
    obtain ⟨_, _, g3, _, _⟩ := cdLoadCode_exec dst c
    exact ⟨v, hPout v hvG, hR1, by rw [g3]; exact hHB, by rw [g3]; omega, hWH, trivial⟩)
  have hpl : (cdPCN cc FB dst room xMax lB Bt Ot).pre.length = lD + 5 := by
    simp [cdPCN, hlD, cc.des_length, stStoreCode]
  have hsl : (cdPCN cc FB dst room xMax lB Bt Ot).suf.length = 4 + (2 + lS) := by
    simp [cdPCN, hlS, cc.ser_length, cdLoadCode, finLoadCode, serPreCode]; omega
  refine ⟨c0, cc.tD + 5, 4 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (cdLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [cdPCN]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hP (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hvD hvG
    rw [hpl] at hpc
    have hvD' := frameDiscipline_mono hvD htm
    have hv' : FDG v c' := ⟨hvD', hvG⟩
    obtain ⟨d1, hbound, -, hR1, hs', hHB⟩ := hFD v c' hvD'
    obtain ⟨_, g2, g3, _, g5⟩ := cdLoadCode_exec dst c'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ :=
      hHpost v (hPout v hvG) hR1 (by rw [g3]; exact hHB) (by rw [g3]; omega) hWH trivial
    refine ⟨⟨v, hv'⟩, o2, o3, hOut _ v hvG o1, ?_⟩
    simp only [InvN, haltSnap]
    rw [o4, g3, o6, g2, d1]
    refine ⟨hHB, hbound, ?_⟩
    exact Repr_stable w enc (fun a _ ha => by rw [o7 a (by rw [g3]; exact ha), g5]) σ s _ hs'

/-- **`resume` codec obligation (`DesSerOKG`) for `resPCN`**, transitioning `InvN … (.prod π σ) k`
to `InvN … σ k'` (`k' < k`, `k ≤ Q`, `2 < dst`) and requiring only `Fits w (Hmax HB Δ Q + cc.tS)`. -/
theorem desSerOKG_resN (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ π Yt Rt : Ty S}
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ))
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Yt.denote → Prop) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (P_out : Rt.denote → Prop) (Out : List Bool → Rt.denote → Prop)
    (hWH : Fits w (Hmax HB Δ Q + cc.tS)) (hL : LayoutOK FB HB dst room) (hdst2 : 2 < dst)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) 0 (cc.desLen Yt) HB cc.tD Yt InD)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (pv : π.denote) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q (.prod π σ) k snap (pv, s))
    (bs : List Bool) (y : Yt.denote) (hin : InOK w HB bs) (hy : InD bs y)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))), P_out v.1)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body)
      (cc.desLen Yt + 11 + lB + 7 + 2) (cc.serLen Rt) HB (Hmax HB Δ Q) cc.tS Rt P_out
      (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))) →
      Out bs' v.1 → dec bs' = rd v.1) :
    DesSerOKG I w M enc A (resPCN cc FB dst room xMax lB Yt Rt)
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) lB tB snap bs cm
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt]) (fun v => (rd v.1, v.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ InvN w enc HB Δ Q σ k' p.2 z.2) := by
  set P := phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body with hPdef
  set lD := cc.desLen Yt with hlD
  set lS := cc.serLen Rt with hlS
  have hrgLen : (resGlue FB).length = 11 := rfl
  have h0 : BlockAt P 0 (cc.des Yt 0 ++ (resGlue FB ++ (body ++ (pairLoadCode dst ++
      (serPreCode ++ (cc.ser Rt (lD + 11 + lB + 7 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, resPCN, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 11) (by simp [hrgLen])
  have h3 := blockAt_cons_right h2 (o' := lD + 11 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 11 + lB + 7) (by simp [pairLoadCode])
  have hrg : BlockAt P lD (resGlue FB) := h1.left
  have hld : BlockAt P (lD + 11 + lB) (pairLoadCode dst) := h3.left
  have hpre : BlockAt P (lD + 11 + lB + 7) serPreCode := h4.left
  obtain ⟨_, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  obtain ⟨xp0, xp1, xp2, xpA, xpB⟩ := hinv3
  set Hm := Hmax HB Δ Q
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  set c0 := loadCfg w snap bs
  obtain ⟨gD, hD⟩ := hDes bs y hy
  have hRG := straight_spec (spec := wireSpec I) w M P (resGlue FB) lD hrg
  rw [hrgLen, ← Nat.zero_add lD] at hRG
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : c0.data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB cc.tD bs c0 := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    exact fits_mono hWH (by omega)
  have hP := det_seq_block
    (block_mono hD (Pre' := fun c => c = c0)
      (Post' := fun _ cD => DesPost w enc HB cc.tD Yt y c0 cD)
      (fun _ _ h => by subst h; exact hDpre) (fun _ _ _ h _ hp => by subst h; exact hp) le_rfl)
    hRG
    (fun c _ _ _ hDp =>
      resGlue_safe w FB (gD c) (fits_mono hFm (by omega))
        (by rw [hDp.2.2.2.2, hst0]; exact fits_mono hFm (by omega)))
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ :=
    (det_post hP (c := c0) (Computational.Proofs.WordRAM.Compile.PhaseSim.ramLoad_pc hload) rfl).2.1
  set cD := gD c0
  set c1 := execs (resGlue FB) cD
  rw [hhp0] at hD1 hD2 hDm
  rw [hst0] at hDst
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a := by
    intro a ha0 ha
    rw [hDm a ha]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  obtain ⟨e1, e2, e3⟩ := resGlue_exec FB cD
  rw [hDst] at e3
  rw [hmD _ (by omega) (by omega), hmD _ (by omega) (by omega)] at e3
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.mem (snap.data.regs regSt + 1))
    (snap.data.mem (snap.data.regs regSt)) (cD.data.regs regX) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem :=
    fun a _ _ => by rw [e3]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem :=
    fun a ha1 ha2 => by rw [e3, u3 a (Or.inr (by omega))]; exact hmD a ha1 ha2
  have hsA : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [show c1.data.mem FB = snap.data.mem (snap.data.regs regSt + 1) by rw [e3]; exact u0]
    exact Repr_transfer w enc hag0 hD1 σ s _ xpB
  have hpA : Repr w enc HB (cD.data.regs regHp) c1.data.mem π pv (c1.data.mem (FB + 1)) := by
    rw [show c1.data.mem (FB + 1) = snap.data.mem (snap.data.regs regSt) by rw [e3]; exact u1]
    exact Repr_transfer w enc hag0 hD1 π pv _ xpA
  have hyA : Repr w enc HB (cD.data.regs regHp) c1.data.mem Yt y (c1.data.mem (FB + 2)) := by
    rw [show c1.data.mem (FB + 2) = cD.data.regs regX by rw [e3]; exact u2]
    exact Repr_stable w enc hag Yt y _ hr
  have hframe : FramePre w enc (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt])
      [0, 1, 2] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons pv (.cons y .nil))) [0, 1, 2] ∧ (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons pv (.cons y .nil)))
    rw [e1, e2]
    refine ⟨⟨hsA, hpA, hyA, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w enc _ _ _ σ s _ hsA, Repr_valFitsW w enc _ _ _ π pv _ hpA,
       Repr_valFitsW w enc _ _ _ Yt y _ hyA, trivial⟩⟩
    intro o ho; simp at ho; omega
  have hL1 := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (lD + 11 + lB) hld
  have hlen7 : (pairLoadCode dst).length = 7 := rfl
  rw [hlen7] at hL1
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 11 + lB + 7) lS HB Hm cc.tS Rt P_out (fun _ => True) (fun _ _ => trivial) Out hpre hser
  let FDG : (Rt.prod σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' ∧
      v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil))))
  have hFD : ∀ v c', FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' →
      c'.data.regs regFp = FB ∧ c'.data.regs regHp ≤ HB + (Q - k' + 1) * Δ ∧
      SafeAll w (pairLoadCode dst) c' ∧
      Repr w enc HB ((execs (pairLoadCode dst) c').data.regs regHp)
        (execs (pairLoadCode dst) c').data.mem Rt v.1
        ((execs (pairLoadCode dst) c').data.regs regX) ∧
      Repr w enc HB (c'.data.regs regHp) c'.data.mem σ v.2
        ((execs (pairLoadCode dst) c').data.regs regSt) ∧
      HB ≤ c'.data.regs regHp := by
    intro v c' ⟨d1, d2, d3, d4, _⟩
    have hpc1' : c1.data.regs regFp = FB := e1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := e2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨_, _, _, x3, x4⟩ := d4
    obtain ⟨g1, g2, g3, _, g5⟩ := pairLoadCode_exec dst c'
    refine ⟨d1, by omega,
      pairLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega)) (by rw [d1]; exact fits_mono hFm (by omega)),
      by rw [g1, g3, g5, d1]; exact x3,
      by rw [g2, d1]; exact x4,
      by omega⟩
  have hSfx := det_seq_block (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).2.2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨_, hbound, -, hR1, _, hHB⟩ := hFD v c hvD
    obtain ⟨_, _, g3, _, _⟩ := pairLoadCode_exec dst c
    exact ⟨v.1, hPout v hvG, hR1, by rw [g3]; exact hHB, by rw [g3]; omega, hWH, trivial⟩)
  have hpl : (resPCN cc FB dst room xMax lB Yt Rt).pre.length = lD + 11 := by
    simp [resPCN, hlD, cc.des_length, hrgLen]
  have hsl : (resPCN cc FB dst room xMax lB Yt Rt).suf.length = 7 + (2 + lS) := by
    simp [resPCN, hlS, cc.ser_length, pairLoadCode, serPreCode]; omega
  refine ⟨c0, cc.tD + 11, 7 + tSH, hw', fun c => execs (resGlue FB) (gD c),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [resPCN]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hP (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hvD hvG
    rw [hpl] at hpc
    have hvD' := frameDiscipline_mono hvD htm
    have hv' : FDG v c' := ⟨hvD', hvG⟩
    obtain ⟨_, hbound, -, hR1, hSt, hHB⟩ := hFD v c' hvD'
    obtain ⟨_, _, g3, _, g5⟩ := pairLoadCode_exec dst c'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ :=
      hHpost v.1 (hPout v hvG) hR1 (by rw [g3]; exact hHB) (by rw [g3]; omega) hWH trivial
    refine ⟨⟨v, hv'⟩, o2, o3, hOut _ v hvG o1, ?_⟩
    simp only [InvN, haltSnap]
    rw [o4, g3, o6]
    refine ⟨hHB, hbound, ?_⟩
    exact Repr_stable w enc (fun a _ ha => by rw [o7 a (by rw [g3]; exact ha), g5]) σ v.2 _ hSt

/-- **Two-stage `finish` codec obligation (`DesSerOKG`) for `fin2PCN`**, requiring only
`Fits w (Hmax HB Δ Q + cc.tS)` and `2 < dst`. -/
theorem desSerOKG_fin2N (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ Bt Yt Ot : Ty S}
    (cm : Comp O I [σ, Bt, Yt] Ot)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → (Ty.prod Bt Yt).denote → Prop) (dec : List Bool → Ot.denote)
    (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (hWH : Fits w (Hmax HB Δ Q + cc.tS)) (hL : LayoutOK FB HB dst room) (hdst2 : 2 < dst)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) 0 (cc.desLen (.prod Bt Yt)) HB
      cc.tD (.prod Bt Yt) InD)
    (k : Nat) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (b : Bt.denote) (y : Yt.denote) (hin : InOK w HB bs) (hby : InD bs (b, y))
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b (.cons y .nil)))), P_out v)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body)
      (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tS Ot P_out
      (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons b (.cons y .nil)))) →
      Out bs' v → dec bs' = v) :
    DesSerOKG I w M enc A (fin2PCN cc FB dst room xMax lB Bt Yt Ot)
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) lB tB snap bs cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) := by
  set P := phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body with hPdef
  set lD := cc.desLen (.prod Bt Yt) with hlD
  set lS := cc.serLen Ot with hlS
  have hfgLen : (finGlue FB).length = 11 := rfl
  have h0 : BlockAt P 0 (cc.des (.prod Bt Yt) 0 ++ (finGlue FB ++ (body ++ (finLoadCode dst ++
      (serPreCode ++ (cc.ser Ot (lD + 11 + lB + 3 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, fin2PCN, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 11) (by simp [hfgLen])
  have h3 := blockAt_cons_right h2 (o' := lD + 11 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 11 + lB + 3) (by simp [finLoadCode])
  have hfg : BlockAt P lD (finGlue FB) := h1.left
  have hld : BlockAt P (lD + 11 + lB) (finLoadCode dst) := h3.left
  have hpre : BlockAt P (lD + 11 + lB + 3) serPreCode := h4.left
  obtain ⟨_, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ Q
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  set c0 := loadCfg w snap bs
  obtain ⟨gD, hD⟩ := hDes bs (b, y) hby
  have hFG := straight_spec (spec := wireSpec I) w M P (finGlue FB) lD hfg
  rw [hfgLen, ← Nat.zero_add lD] at hFG
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : c0.data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB cc.tD bs c0 := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    exact fits_mono hWH (by omega)
  have hP := det_seq_block
    (block_mono hD (Pre' := fun c => c = c0)
      (Post' := fun _ cD => DesPost w enc HB cc.tD (.prod Bt Yt) (b, y) c0 cD)
      (fun _ _ h => by subst h; exact hDpre) (fun _ _ _ h _ hp => by subst h; exact hp) le_rfl)
    hFG
    (fun c _ _ _ hDp =>
      finGlue_safe w FB (gD c) (fits_mono hFm (by omega))
        (by
          have h1 := hDp.1.2.2.1
          have h2 := hDp.2.2.1
          rw [hhp0] at h2
          exact fits_mono hFm (by omega)))
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ :=
    (det_post hP (c := c0) (Computational.Proofs.WordRAM.Compile.PhaseSim.ramLoad_pc hload) rfl).2.1
  set cD := gD c0
  set c1 := execs (finGlue FB) cD
  rw [hhp0] at hD1 hD2 hDm
  rw [hst0] at hDst
  obtain ⟨xr0, xr1, xr2, xrA, xrB⟩ := hr
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a := by
    intro a ha0 ha
    rw [hDm a ha]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  obtain ⟨e1, e2, e3, e4⟩ := finGlue_exec FB cD
  rw [hDst] at e3 e4
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.regs regSt)
    (cD.data.mem (cD.data.regs regX)) (cD.data.mem (cD.data.regs regX + 1)) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem :=
    fun a _ _ => by rw [e4]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem :=
    fun a ha1 ha2 => by rw [e4, u3 a (Or.inr (by omega))]; exact hmD a ha1 ha2
  have hsA : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [show c1.data.mem FB = snap.data.regs regSt by rw [e4]; exact u0]
    exact Repr_transfer w enc hag0 hD1 σ s _ hinv3
  have hbA : Repr w enc HB (cD.data.regs regHp) c1.data.mem Bt b (c1.data.mem (FB + 1)) := by
    rw [show c1.data.mem (FB + 1) = cD.data.mem (cD.data.regs regX) by rw [e4]; exact u1]
    exact Repr_stable w enc hag Bt b _ xrA
  have hyA : Repr w enc HB (cD.data.regs regHp) c1.data.mem Yt y (c1.data.mem (FB + 2)) := by
    rw [show c1.data.mem (FB + 2) = cD.data.mem (cD.data.regs regX + 1) by rw [e4]; exact u2]
    exact Repr_stable w enc hag Yt y _ xrB
  have hframe : FramePre w enc (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt])
      [0, 1, 2] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b (.cons y .nil))) [0, 1, 2] ∧ (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons b (.cons y .nil)))
    rw [e1, e2]
    refine ⟨⟨hsA, hbA, hyA, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w enc _ _ _ σ s _ hsA, Repr_valFitsW w enc _ _ _ Bt b _ hbA,
       Repr_valFitsW w enc _ _ _ Yt y _ hyA, trivial⟩⟩
    intro o ho; simp at ho; omega
  have hL1 := straight_spec (spec := wireSpec I) w M P (finLoadCode dst) (lD + 11 + lB) hld
  have hlen3 : (finLoadCode dst).length = 3 := rfl
  rw [hlen3] at hL1
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 11 + lB + 3) lS HB Hm cc.tS Ot P_out (fun _ => True) (fun _ _ => trivial) Out hpre hser
  let FDG : Ot.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc Ot HB dst room tB c1 v c' ∧
      v ∈ gsupp I A (wireEval cm (.cons s (.cons b (.cons y .nil))))
  have hFD : ∀ v c', FrameDiscipline w enc Ot HB dst room tB c1 v c' →
      SafeAll w (finLoadCode dst) c' ∧
      Repr w enc HB ((execs (finLoadCode dst) c').data.regs regHp)
        (execs (finLoadCode dst) c').data.mem Ot v
        ((execs (finLoadCode dst) c').data.regs regX) ∧
      HB ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ Hm := by
    intro v c' ⟨d1, d2, d3, d4, _⟩
    have hpc1' : c1.data.regs regFp = FB := e1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := e2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨g1, _, g3, _, g5⟩ := finLoadCode_exec dst c'
    refine ⟨finLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega)),
      by rw [g1, g3, g5, d1]; exact d4,
      by omega, by omega⟩
  have hSfx := det_seq_block (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨-, hR1, hHB, hHm1⟩ := hFD v c hvD
    obtain ⟨_, _, g3, _, _⟩ := finLoadCode_exec dst c
    exact ⟨v, hPout v hvG, hR1, by rw [g3]; exact hHB, by rw [g3]; exact hHm1, hWH, trivial⟩)
  have hpl : (fin2PCN cc FB dst room xMax lB Bt Yt Ot).pre.length = lD + 11 := by
    simp [fin2PCN, hlD, cc.des_length, hfgLen]
  have hsl : (fin2PCN cc FB dst room xMax lB Bt Yt Ot).suf.length = 3 + (2 + lS) := by
    simp [fin2PCN, hlS, cc.ser_length, finLoadCode, serPreCode]; omega
  refine ⟨c0, cc.tD + 11, 3 + tSH, hw', fun c => execs (finGlue FB) (gD c),
    fun c => gH (execs (finLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [fin2PCN]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hP (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hvD hvG
    rw [hpl] at hpc
    have hvD' := frameDiscipline_mono hvD htm
    have hv' : FDG v c' := ⟨hvD', hvG⟩
    obtain ⟨-, hR1, hHB, hHm1⟩ := hFD v c' hvD'
    obtain ⟨_, _, g3, _, _⟩ := finLoadCode_exec dst c'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, -, -, -, -⟩ :=
      hHpost v (hPout v hvG) hR1 (by rw [g3]; exact hHB) (by rw [g3]; exact hHm1) hWH trivial
    exact ⟨⟨v, hv'⟩, o2, o3, hOut _ v hvG o1⟩

/-- **`handlePre` codec obligation (`DesSerOKG`) for `prePCN`** (no `shift1Code` and no `serPostCode`,
because `cc.ser (.sum Rt Ct)` directly emits `false :: resp` on `.inl` and `true :: chBits` on
`.inr` via `fsRatchetPreBitTSer`), requiring only `Fits w (Hmax HB Δ Q + cc.tS)` and
`cc.tD + tB + 2 ≤ Δ`. -/
theorem desSerOKG_preN (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ π Qt Rt Ct : Ty S}
    (cm : Comp O I [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ))))
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (rd : Rt.denote → β) (decR : List Bool → β)
    (decCh : List Bool → Ct.denote)
    (P_out : (Ty.sum Rt Ct).denote → Prop) (Out : List Bool → (Ty.sum Rt Ct).denote → Prop)
    (hWH : Fits w (Hmax HB Δ Q + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : cc.tD + tB + 2 ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (k k₁ k₂ : Nat) (hk₁ : k₁ < k) (hk₂ : k₂ < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q)
    (hPoutL : ∀ r s', .inl (r, s') ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      P_out (.inl r))
    (hPoutR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      P_out (.inr c))
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body)
      (cc.desLen Qt + 5 + lB + 15 + 2) (cc.serLen (.sum Rt Ct)) HB (Hmax HB Δ Q) cc.tS (.sum Rt Ct)
      P_out (fun _ => True) Out)
    (hOutL : ∀ bs' r s', .inl (r, s') ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      Out bs' (.inl r) → ∃ resp, bs' = false :: resp ∧ decR resp = rd r)
    (hOutR : ∀ bs' c pv s', .inr (c, pv, s') ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      Out bs' (.inr c) → ∃ chBits, bs' = true :: chBits ∧ decCh chBits = c) :
    DesSerOKG I w M enc A (prePCN cc FB dst room xMax lB Qt Rt Ct)
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧ InvN w enc HB Δ Q σ k₁ p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ decCh chBits = c ∧
              InvN w enc HB Δ Q (.prod π σ) k₂ p.2 (pv, s')) := by
  set P := phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body with hPdef
  set lD := cc.desLen Qt with hlD
  set lS := cc.serLen (.sum Rt Ct) with hlS
  have hplLen : (preLoadCode dst).length = 15 := rfl
  have h0 : BlockAt P 0 (cc.des Qt 0 ++ (stStoreCode FB ++ (body ++ (preLoadCode dst ++
      (serPreCode ++ (cc.ser (.sum Rt Ct) (lD + 5 + lB + 15 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, prePCN, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 5 + lB + 15) (by simp [hplLen])
  have hst : BlockAt P lD (stStoreCode FB) := h1.left
  have hld : BlockAt P (lD + 5 + lB) (preLoadCode dst) := h3.left
  have hpre : BlockAt P (lD + 5 + lB + 15) serPreCode := h4.left
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ Q
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hk1a : (Q - k + 1) * Δ + Δ ≤ (Q - k₁ + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk1b : (Q - k₁ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hk2a : (Q - k + 1) * Δ + Δ ≤ (Q - k₂ + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2b : (Q - k₂ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  set c0 := loadCfg w snap bs
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hP := desStore_spec w M enc P 0 lD FB HB cc.tD Qt bs q (by simpa using hD)
    (by simpa using hst) (fits_mono hFm (by omega))
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  have hDpre : DesPre w HB cc.tD bs c0 := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    exact fits_mono hWH (by omega)
  obtain ⟨_, hPpost, -⟩ := det_post hP (c := c0) rfl hDpre
  set cD := gD c0
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, _, f6, f7, f8⟩ :=
    desStore_facts w enc FB HB cc.tD Qt q c0 hPpost (by omega)
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]
    exact Repr_transfer w enc hagree (by omega) σ s _ hinv3
  have hframe : FramePre w enc (.cons s (.cons q .nil) : Env [σ, Qt]) [0, 1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons q .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons q .nil))
    rw [f1, f2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w enc _ _ _ σ s _ hs, Repr_valFitsW w enc _ _ _ Qt q _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  have hL1 := straight_spec (spec := wireSpec I) w M P (preLoadCode dst) (lD + 5 + lB) hld
  rw [hplLen] at hL1
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 5 + lB + 15) lS HB Hm cc.tS (.sum Rt Ct) P_out (fun _ => True) (fun _ _ => trivial) Out
    hpre hser
  let RetT : Ty S := .sum (.prod Rt σ) (.prod Ct (.prod π σ))
  let stripU : RetT.denote → (Ty.sum Rt Ct).denote
    | .inl (r, _) => .inl r
    | .inr (c, _, _) => .inr c
  let FDG : RetT.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc RetT HB dst room tB c1 v c' ∧
      v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil)))
  have hFD : ∀ v c', FrameDiscipline w enc RetT HB dst room tB c1 v c' →
      v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      SafeAll w (preLoadCode dst) c' ∧
      P_out (stripU v) ∧
      Repr w enc HB ((execs (preLoadCode dst) c').data.regs regHp)
        (execs (preLoadCode dst) c').data.mem (.sum Rt Ct) (stripU v)
        ((execs (preLoadCode dst) c').data.regs regX) ∧
      HB ≤ (execs (preLoadCode dst) c').data.regs regHp ∧
      (execs (preLoadCode dst) c').data.regs regHp ≤ Hm ∧
      (c'.data.regs regHp + 2 ≤ HB + (Q - k₁ + 1) * Δ) ∧
      (c'.data.regs regHp + 2 ≤ HB + (Q - k₂ + 1) * Δ) ∧
      match v with
      | .inl (_, s') =>
          Repr w enc HB ((execs (preLoadCode dst) c').data.regs regHp)
            (execs (preLoadCode dst) c').data.mem σ s'
            ((execs (preLoadCode dst) c').data.regs regSt)
      | .inr (_, pv, s') =>
          Repr w enc HB ((execs (preLoadCode dst) c').data.regs regHp)
            (execs (preLoadCode dst) c').data.mem (.prod π σ) (pv, s')
            ((execs (preLoadCode dst) c').data.regs regSt) := by
    intro v c' ⟨d1, d2, d3, d4, _⟩ hvG
    have hpc1' : c1.data.regs regFp = FB := f1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := f2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨g1, g2, g3, _, g5⟩ := preLoadCode_exec dst c'
    rw [d1] at g2 g5
    set cL := execs (preLoadCode dst) c'
    obtain ⟨u0, u1, u2⟩ := upd2_apply c'.data.mem (c'.data.mem (c'.data.mem (FB + dst)))
      (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1))) (c'.data.regs regHp)
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a _ ha => by rw [g5]; exact u2 a ha
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (c'.data.mem (FB + dst)) := by
      rw [g5]; exact u0
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) =
        c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
      rw [g5]; exact u1
    rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hrR, hsR⟩ := d4
      refine ⟨preLoadCode_safe w dst c' (fits_mono hFm (by omega))
          (by rw [d1]; exact fits_mono hFm (by omega)) (by rw [d1]; omega) (by rw [d1]; omega)
          (fits_mono hFm (by omega)),
        hPoutL r s' hvG, ?_, by rw [g3]; omega, by rw [g3]; omega, by omega, by omega, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL0, ptag], ?_⟩
        rw [hmL1]; exact Repr_transfer w enc hagL (by omega) Rt r _ hrR
      · rw [g3, g2]
        exact Repr_transfer w enc hagL (by omega) σ s' _ hsR
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hcR, hpsR⟩ := d4
      refine ⟨preLoadCode_safe w dst c' (fits_mono hFm (by omega))
          (by rw [d1]; exact fits_mono hFm (by omega)) (by rw [d1]; omega) (by rw [d1]; omega)
          (fits_mono hFm (by omega)),
        hPoutR c pv s' hvG, ?_, by rw [g3]; omega, by rw [g3]; omega, by omega, by omega, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL0, ptag], ?_⟩
        rw [hmL1]; exact Repr_transfer w enc hagL (by omega) Ct c _ hcR
      · rw [g3, g2]
        exact Repr_transfer w enc hagL (by omega) (.prod π σ) (pv, s') _ hpsR
  have hSfx := det_seq_block (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
      (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨_, hPu, hRu, hHBu, hHmu, _, _, _⟩ := hFD v c hvD hvG
    exact ⟨stripU v, hPu, hRu, hHBu, hHmu, hWH, trivial⟩)
  have hpl : (prePCN cc FB dst room xMax lB Qt Rt Ct).pre.length = lD + 5 := by
    simp [prePCN, hlD, cc.des_length, stStoreCode]
  have hsl : (prePCN cc FB dst room xMax lB Qt Rt Ct).suf.length = 15 + (2 + lS) := by
    simp [prePCN, hlS, cc.ser_length, hplLen, serPreCode]; omega
  refine ⟨c0, cc.tD + 5, 15 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (preLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [prePCN]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hP (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hvD hvG
    rw [hpl] at hpc
    have hvD' := frameDiscipline_mono hvD htm
    have hv' : FDG v c' := ⟨hvD', hvG⟩
    obtain ⟨_, hPu, hRu, hHBu, hHmu, hbd1, hbd2, hStR⟩ := hFD v c' hvD' hvG
    obtain ⟨_, _, g3, _, _⟩ := preLoadCode_exec dst c'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ := hHpost (stripU v) hPu hRu hHBu hHmu hWH trivial
    refine ⟨⟨v, hv'⟩, o2, o3, ?_⟩
    rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
    · obtain ⟨resp, hresp1, hresp2⟩ := hOutL _ r s' hvG o1
      refine ⟨resp, hresp1, hresp2, ?_⟩
      simp only [InvN, haltSnap]
      rw [o4, o6]
      refine ⟨hHBu, by rw [g3]; exact hbd1, ?_⟩
      exact Repr_stable w enc (fun a _ ha => o7 a ha) σ s' _ hStR
    · obtain ⟨chBits, hch1, hch2⟩ := hOutR _ c pv s' hvG o1
      refine ⟨chBits, hch1, hch2, ?_⟩
      simp only [InvN, haltSnap]
      rw [o4, o6]
      refine ⟨hHBu, by rw [g3]; exact hbd2, ?_⟩
      exact Repr_stable w enc (fun a _ ha => o7 a ha) (.prod π σ) (pv, s') _ hStR

end TwoStageNativeCodec

/-! ### `BlockAt` extractors for `nativeRC2` phase programs -/

section BlockAtNat2

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

theorem blockAt_rc2_init_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init) 1
      (ccI.des rIn 1) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init.pre.length =
      1 + ccI.desLen rIn + 5 := by
    simp [nativeRC2, initPCN, ccI.des_length, stStoreCode]; omega
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (ccI.des rIn 1 ++
      (stStoreCode FB ++ (compileComp w E EC R.init [1] dst (1 + ccI.desLen rIn + 5) ++
        (pairLoadCode dst ++ (serPreCode ++
          (ccI.ser aIn (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) ++
            [.halt regOut regLen]))))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, initPCN, List.append_assoc]
    exact blockAt_whole _
  exact (blockAt_cons_right h0 (o' := 1) (by simp)).left

theorem blockAt_rc2_init_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat)
    (hl : (compileComp w E EC R.init [1] dst (1 + ccI.desLen rIn + 5)).length =
      compLen E EC R.init) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2)
      (ccI.ser aIn (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2)) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init.pre.length =
      1 + ccI.desLen rIn + 5 := by
    simp [nativeRC2, initPCN, ccI.des_length, stStoreCode]; omega
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (ccI.des rIn 1 ++
      (stStoreCode FB ++ (compileComp w E EC R.init [1] dst (1 + ccI.desLen rIn + 5) ++
        (pairLoadCode dst ++ (serPreCode ++
          (ccI.ser aIn (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) ++
            [.halt regOut regLen]))))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, initPCN, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := 1) (by simp)
  have h2 := blockAt_cons_right h1 (o' := 1 + ccI.desLen rIn) (by simp [ccI.des_length])
  have h3 := blockAt_cons_right h2 (o' := 1 + ccI.desLen rIn + 5) (by simp [stStoreCode])
  have h4 := blockAt_cons_right h3 (o' := 1 + ccI.desLen rIn + 5 + compLen E EC R.init) (by simp [hl])
  have h5 := blockAt_cons_right h4 (o' := 1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7)
    (by simp [pairLoadCode])
  have h6 := blockAt_cons_right h5 (o' := 1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2)
    (by simp [serPreCode])
  exact h6.left

theorem blockAt_rc2_pre_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre) 0
      (ccP.des Cd.Q 0) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre.pre.length =
      ccP.desLen Cd.Q + 5 := by
    simp [nativeRC2, prePCN, ccP.des_length, stStoreCode]
  have h0 : BlockAt P 0 (ccP.des Cd.Q 0 ++
      (stStoreCode FB ++ (compileComp w E EC R.handlePre [0, 1] dst (ccP.desLen Cd.Q + 5) ++
        (preLoadCode dst ++ (serPreCode ++
          (ccP.ser (.sum Cd.R ch) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, prePCN, List.append_assoc]
    exact blockAt_whole _
  exact h0.left

theorem blockAt_rc2_pre_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat)
    (hl : (compileComp w E EC R.handlePre [0, 1] dst (ccP.desLen Cd.Q + 5)).length =
      compLen E EC R.handlePre) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre)
      (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
      (ccP.ser (.sum Cd.R ch) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre.pre.length =
      ccP.desLen Cd.Q + 5 := by
    simp [nativeRC2, prePCN, ccP.des_length, stStoreCode]
  have h0 : BlockAt P 0 (ccP.des Cd.Q 0 ++
      (stStoreCode FB ++ (compileComp w E EC R.handlePre [0, 1] dst (ccP.desLen Cd.Q + 5) ++
        (preLoadCode dst ++ (serPreCode ++
          (ccP.ser (.sum Cd.R ch) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, prePCN, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := ccP.desLen Cd.Q) (by simp [ccP.des_length])
  have h2 := blockAt_cons_right h1 (o' := ccP.desLen Cd.Q + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre) (by simp [hl])
  have h4 := blockAt_cons_right h3 (o' := ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15)
    (by simp [preLoadCode])
  have h5 := blockAt_cons_right h4 (o' := ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
    (by simp [serPreCode])
  exact h5.left

theorem blockAt_rc2_cd_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone) 0
      (ccC.des aOut 0) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd.pre.length =
      ccC.desLen aOut + 5 := by
    simp [nativeRC2, cdPCN, ccC.des_length, stStoreCode]
  have h0 : BlockAt P 0 (ccC.des aOut 0 ++
      (stStoreCode FB ++ (compileComp w E EC R.chDone [0, 1] dst (ccC.desLen aOut + 5) ++
        (cdLoadCode dst ++ (serPreCode ++
          (ccC.ser ch (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, cdPCN, List.append_assoc]
    exact blockAt_whole _
  exact h0.left

theorem blockAt_rc2_cd_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat)
    (hl : (compileComp w E EC R.chDone [0, 1] dst (ccC.desLen aOut + 5)).length =
      compLen E EC R.chDone) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone)
      (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2)
      (ccC.ser ch (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2)) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd.pre.length =
      ccC.desLen aOut + 5 := by
    simp [nativeRC2, cdPCN, ccC.des_length, stStoreCode]
  have h0 : BlockAt P 0 (ccC.des aOut 0 ++
      (stStoreCode FB ++ (compileComp w E EC R.chDone [0, 1] dst (ccC.desLen aOut + 5) ++
        (cdLoadCode dst ++ (serPreCode ++
          (ccC.ser ch (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, cdPCN, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := ccC.desLen aOut) (by simp [ccC.des_length])
  have h2 := blockAt_cons_right h1 (o' := ccC.desLen aOut + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := ccC.desLen aOut + 5 + compLen E EC R.chDone) (by simp [hl])
  have h4 := blockAt_cons_right h3 (o' := ccC.desLen aOut + 5 + compLen E EC R.chDone + 4)
    (by simp [cdLoadCode, finLoadCode])
  have h5 := blockAt_cons_right h4 (o' := ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2)
    (by simp [serPreCode])
  exact h5.left

theorem blockAt_rc2_res_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume) 0
      (ccR.des rIn2 0) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res.pre.length =
      ccR.desLen rIn2 + 11 := by
    simp [nativeRC2, resPCN, ccR.des_length]; rfl
  have h0 : BlockAt P 0 (ccR.des rIn2 0 ++
      (resGlue FB ++ (compileComp w E EC R.resume [0, 1, 2] dst (ccR.desLen rIn2 + 11) ++
        (pairLoadCode dst ++ (serPreCode ++
          (ccR.ser Cd.R (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, resPCN, List.append_assoc]
    exact blockAt_whole _
  exact h0.left

theorem blockAt_rc2_res_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat)
    (hl : (compileComp w E EC R.resume [0, 1, 2] dst (ccR.desLen rIn2 + 11)).length =
      compLen E EC R.resume) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume)
      (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2)
      (ccR.ser Cd.R (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2)) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res.pre.length =
      ccR.desLen rIn2 + 11 := by
    simp [nativeRC2, resPCN, ccR.des_length]; rfl
  have h0 : BlockAt P 0 (ccR.des rIn2 0 ++
      (resGlue FB ++ (compileComp w E EC R.resume [0, 1, 2] dst (ccR.desLen rIn2 + 11) ++
        (pairLoadCode dst ++ (serPreCode ++
          (ccR.ser Cd.R (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, resPCN, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := ccR.desLen rIn2) (by simp [ccR.des_length])
  have h2 := blockAt_cons_right h1 (o' := ccR.desLen rIn2 + 11) (by rfl)
  have h3 := blockAt_cons_right h2 (o' := ccR.desLen rIn2 + 11 + compLen E EC R.resume) (by simp [hl])
  have h4 := blockAt_cons_right h3 (o' := ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7)
    (by simp [pairLoadCode])
  have h5 := blockAt_cons_right h4 (o' := ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2)
    (by simp [serPreCode])
  exact h5.left

theorem blockAt_rc2_post_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost) 0
      (ccO.des Cd.Q 0) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post.pre.length =
      ccO.desLen Cd.Q + 5 := by
    simp [nativeRC2, handlePCN, ccO.des_length, stStoreCode]
  have h0 : BlockAt P 0 (ccO.des Cd.Q 0 ++
      (stStoreCode FB ++ (compileComp w E EC R.handlePost [0, 1] dst (ccO.desLen Cd.Q + 5) ++
        (pairLoadCode dst ++ (serPreCode ++
          (ccO.ser Cd.R (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, handlePCN, List.append_assoc]
    exact blockAt_whole _
  exact h0.left

theorem blockAt_rc2_post_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat)
    (hl : (compileComp w E EC R.handlePost [0, 1] dst (ccO.desLen Cd.Q + 5)).length =
      compLen E EC R.handlePost) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost)
      (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2)
      (ccO.ser Cd.R (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2)) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post.pre.length =
      ccO.desLen Cd.Q + 5 := by
    simp [nativeRC2, handlePCN, ccO.des_length, stStoreCode]
  have h0 : BlockAt P 0 (ccO.des Cd.Q 0 ++
      (stStoreCode FB ++ (compileComp w E EC R.handlePost [0, 1] dst (ccO.desLen Cd.Q + 5) ++
        (pairLoadCode dst ++ (serPreCode ++
          (ccO.ser Cd.R (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, handlePCN, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := ccO.desLen Cd.Q) (by simp [ccO.des_length])
  have h2 := blockAt_cons_right h1 (o' := ccO.desLen Cd.Q + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost) (by simp [hl])
  have h4 := blockAt_cons_right h3 (o' := ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7)
    (by simp [pairLoadCode])
  have h5 := blockAt_cons_right h4 (o' := ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2)
    (by simp [serPreCode])
  exact h5.left

theorem blockAt_rc2_fin_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish) 0
      (ccF.des (.prod aOut rIn2) 0) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin.pre.length =
      ccF.desLen (.prod aOut rIn2) + 11 := by
    simp [nativeRC2, fin2PCN, ccF.des_length]; rfl
  have h0 : BlockAt P 0 (ccF.des (.prod aOut rIn2) 0 ++
      (finGlue FB ++ (compileComp w E EC R.finish [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11) ++
        (finLoadCode dst ++ (serPreCode ++
          (ccF.ser out (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, fin2PCN, List.append_assoc]
    exact blockAt_whole _
  exact h0.left

theorem blockAt_rc2_fin_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF : Nat)
    (hl : (compileComp w E EC R.finish [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11)).length =
      compLen E EC R.finish) :
    BlockAt (compilePhase w E EC
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish)
      (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2)
      (ccF.ser out (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2)) := by
  set P := compilePhase w E EC
    (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish with hP
  have hpre : (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin.pre.length =
      ccF.desLen (.prod aOut rIn2) + 11 := by
    simp [nativeRC2, fin2PCN, ccF.des_length]; rfl
  have h0 : BlockAt P 0 (ccF.des (.prod aOut rIn2) 0 ++
      (finGlue FB ++ (compileComp w E EC R.finish [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11) ++
        (finLoadCode dst ++ (serPreCode ++
          (ccF.ser out (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) ++
            [.halt regOut regLen])))))) := by
    rw [hP, compilePhase, hpre]
    simp only [phaseProg, nativeRC2, fin2PCN, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := ccF.desLen (.prod aOut rIn2)) (by simp [ccF.des_length])
  have h2 := blockAt_cons_right h1 (o' := ccF.desLen (.prod aOut rIn2) + 11) (by rfl)
  have h3 := blockAt_cons_right h2
    (o' := ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish) (by simp [hl])
  have h4 := blockAt_cons_right h3
    (o' := ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3) (by simp [finLoadCode])
  have h5 := blockAt_cons_right h4
    (o' := ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) (by simp [serPreCode])
  exact h5.left

end BlockAtNat2

section TwoStageNativeAssembly

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Bit-exact 2-stage codec holes bundle for `nativeRC2`, supporting per-phase `CodecCode`s
(`ccI ccP ccC ccR ccO ccF`) and pause-query-indexed `ReachP : G.Domain → R.π → R.σ → Prop`. -/
structure NatCodecHoles2RBT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S)
    (FB HB dst xI xP xC xR xO xF Δ : Nat)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  hw0 : 0 < w
  hdst2 : 2 < dst
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xPre : ∃ X, CompXB A E EC R.handlePre X ∧ ∀ n t snap s, Q_in t → n < q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ ((n + 1) + q₂ + 2) snap s →
    Reach1 (n + 1) s → X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xP
  xCD : ∃ X, CompXB A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + q₂ + 2) snap s → Reach1 n s →
    X (.cons s (.cons b .nil)) ≤ xC
  xRes : ∃ X, CompXB A E EC R.resume X ∧ ∀ t snap pv s y, Q_in t → YOK y →
    InvN w enc HB Δ (q₁ + q₂ + 2) (.prod R.π R.σ) (q₂ + 1) snap (pv, s) →
    ReachP t pv s → X (.cons s (.cons pv (.cons y .nil))) ≤ xR
  xPost : ∃ X, CompXB A E EC R.handlePost X ∧ ∀ n t snap s, Q_in t → n < q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + 1) snap s → Reach2 (n + 1) s →
    X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xO
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ n snap s → Reach2 n s →
    X (.cons s (.cons b (.cons y .nil))) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layPre : LayoutOK FB HB dst (compReq E EC R.handlePre)
  layCD : LayoutOK FB HB dst (compReq E EC R.chDone)
  layRes : LayoutOK FB HB dst (compReq E EC R.resume)
  layPost : LayoutOK FB HB dst (compReq E EC R.handlePost)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  widthI : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccI.tS)
  widthP : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccP.tS)
  widthC : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccC.tS)
  widthR : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccR.tS)
  widthO : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccO.tS)
  widthF : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccF.tS)
  ΔInit : ccI.tD + (B * R.init.cost + xI) ≤ Δ
  ΔPre : ccP.tD + (B * R.handlePre.cost + xP) + 2 ≤ Δ
  ΔCD : ccC.tD + (B * R.chDone.cost + xC) ≤ Δ
  ΔRes : ccR.tD + (B * R.resume.cost + xR) ≤ Δ
  ΔPost : ccO.tD + (B * R.handlePost.cost + xO) ≤ Δ
  ΔFin : ccF.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init) 1
      (ccI.desLen rIn) HB ccI.tD rIn InD ∧
    InD (ws.cIn₁.encode x) x ∧ InOK w HB (ws.cIn₁.encode x)
  desPre : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre) 0
      (ccP.desLen Cd.Q) HB ccP.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desCD : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone) 0
      (ccC.desLen aOut) HB ccC.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  desRes : ∃ InD : List Bool → rIn2.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume) 0
      (ccR.desLen rIn2) HB ccR.tD rIn2 InD ∧
    ∀ y, YOK y → InD (ws.cIn₂.encode y) y ∧ InOK w HB (ws.cIn₂.encode y)
  desPost : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost) 0
      (ccO.desLen Cd.Q) HB ccO.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desFin : ∃ InD : List Bool → (Ty.prod aOut rIn2).denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish) 0
      (ccF.desLen (.prod aOut rIn2)) HB ccF.tD (.prod aOut rIn2) InD ∧
    ∀ b y, YOK y → InD (ws.cAOut.encode b ++ ws.cIn₂.encode y) (b, y) ∧
      InOK w HB (ws.cAOut.encode b ++ ws.cIn₂.encode y)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (ccI.serLen aIn) HB
      (Hmax HB Δ (q₁ + q₂ + 2)) ccI.tS aIn (fun _ => True) (fun _ => True) Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∃ (P_out : (Ty.sum Cd.R ch).denote → Prop)
      (Out : List Bool → (Ty.sum Cd.R ch).denote → Prop),
      (∀ r s', .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        P_out (.inl r)) ∧
      (∀ c pv s',
        .inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        P_out (.inr c)) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre)
        (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
        (ccP.serLen (.sum Cd.R ch)) HB (Hmax HB Δ (q₁ + q₂ + 2)) ccP.tS (.sum Cd.R ch)
        P_out (fun _ => True) Out ∧
      (∀ bs r s',
        .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs (.inl r) → ∃ resp, bs = false :: resp ∧ ws.game.decR t resp = Cd.rdec t r) ∧
      (∀ bs c pv s',
        .inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs (.inr c) → ∃ chBits, bs = true :: chBits ∧ ws.cCh.decodeOut chBits = c)
  serCD : ∀ n s b, n ≤ q₁ → Reach1 n s →
    ∃ (P_out : ch.denote → Prop) (Out : List Bool → ch.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone)
        (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) (ccC.serLen ch) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccC.tS ch P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))) →
        Out bs v → ws.cCh.decodeOut bs = v
  serRes : ∀ t pv s y, Q_in t → YOK y → ReachP t pv s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume)
        (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2) (ccR.serLen Cd.R) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccR.tS Cd.R P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) →
        Out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1
  serPost : ∀ n t s, Q_in t → n < q₂ → Reach2 (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost)
        (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2) (ccO.serLen Cd.R) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccO.tS Cd.R P_out
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc t)
          (c.data.mem (FB + 1))) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1
  serFin : ∀ n s b y, YOK y → n ≤ q₂ → Reach2 n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))), P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish)
        (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) (ccF.serLen out) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccF.tS out P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ ((n + 1) + q₂ + 2) snap s →
    Reach1 (n + 1) s → compFitsW w enc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + q₂ + 2) snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ t snap pv s y, Q_in t → YOK y →
    InvN w enc HB Δ (q₁ + q₂ + 2) (.prod R.π R.σ) (q₂ + 1) snap (pv, s) →
    ReachP t pv s → compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + 1) snap s → Reach2 (n + 1) s →
    compFitsW w enc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QYT R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

/-- `NatCodecHoles2RBT` discharges `FsSimW.RedHoles2NYBT` at `nativeRC2`. -/
theorem NatCodecHoles2RBT.toRYBT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    {ccI ccP ccC ccR ccO ccF : CodecCode S}
    {FB HB dst xI xP xC xR xO xF Δ : Nat}
    {ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote}
    {Reach1 Reach2 : Nat → R.σ.denote → Prop}
    {ReachP : G.Domain → R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : Nat} {x : rIn.denote}
    (h : NatCodecHoles2RBT B w M enc A Q_in YOK E EC R ccI ccP ccC ccR ccO ccF
      FB HB dst xI xP xC xR xO xF Δ ws Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedHoles2NYBT B w M enc A Q_in YOK E EC R
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF) ws
      (fun n snap s => InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + q₂ + 2) snap s)
      (fun n snap s => InvN w enc HB Δ (q₁ + q₂ + 2) R.σ n snap s)
      (fun _ snap pv s => InvN w enc HB Δ (q₁ + q₂ + 2) (.prod R.π R.σ) (q₂ + 1) snap (pv, s))
      Reach1 Reach2 ReachP q₁ q₂ x := by
  set Q := q₁ + q₂ + 2
  set rc := nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XP, hXP, hXPb⟩ := h.xPre
  obtain ⟨XC, hXC, hXCb⟩ := h.xCD
  obtain ⟨XR, hXR, hXRb⟩ := h.xRes
  obtain ⟨XO, hXO, hXOb⟩ := h.xPost
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have lI := ((h.gen hB hw).init hXI).1
  have lP := ((h.gen hB hw).handlePre hXP).1
  have lC := ((h.gen hB hw).chDone hXC).1
  have lR := ((h.gen hB hw).resume hXR).1
  have lO := ((h.gen hB hw).handlePost hXO).1
  have lF := ((h.gen hB hw).finish hXF).1
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := h.desInit
  obtain ⟨DP, hDP, hDPt⟩ := h.desPre
  obtain ⟨DC, hDC, hDCb⟩ := h.desCD
  obtain ⟨DR, hDR, hDRy⟩ := h.desRes
  obtain ⟨DO, hDO, hDOt⟩ := h.desPost
  obtain ⟨DF, hDF, hDFby⟩ := h.desFin
  obtain ⟨OI, hOI, hOIo⟩ := h.serInit
  have hPinit : compilePhase w E EC rc.init R.init =
      phaseProg (initPCN ccI FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + ccI.desLen rIn + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [ccI.des_length, stStoreCode]; omega
  have hPpre : compilePhase w E EC rc.pre R.handlePre =
      phaseProg (prePCN ccP FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre)
          Cd.Q Cd.R ch)
        (compileComp w E EC R.handlePre [0, 1] dst (ccP.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, prePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handlePre [0, 1] dst) ?_)
    simp [ccP.des_length, stStoreCode]
  have hPcd : compilePhase w E EC rc.cd R.chDone =
      phaseProg (cdPCN ccC FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch)
        (compileComp w E EC R.chDone [0, 1] dst (ccC.desLen aOut + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, cdPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.chDone [0, 1] dst) ?_)
    simp [ccC.des_length, stStoreCode]
  have hPres : compilePhase w E EC rc.res R.resume =
      phaseProg (resPCN ccR FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R)
        (compileComp w E EC R.resume [0, 1, 2] dst (ccR.desLen rIn2 + 11)) := by
    dsimp only [compilePhase, rc, nativeRC2, resPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.resume [0, 1, 2] dst) ?_)
    simp [ccR.des_length]; rfl
  have hPpost : compilePhase w E EC rc.post R.handlePost =
      phaseProg (handlePCN ccO FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
          Cd.Q Cd.R)
        (compileComp w E EC R.handlePost [0, 1] dst (ccO.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handlePost [0, 1] dst) ?_)
    simp [ccO.des_length, stStoreCode]
  have hPfin : compilePhase w E EC rc.fin R.finish =
      phaseProg (fin2PCN ccF FB dst (compReq E EC R.finish) xF (compLen E EC R.finish)
          aOut rIn2 out)
        (compileComp w E EC R.finish [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11)) := by
    dsimp only [compilePhase, rc, nativeRC2, fin2PCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1, 2] dst) ?_)
    simp [ccF.des_length]; rfl
  refine
    { extOK := h.extOK
      gInit := fun hB' hw' => ⟨XI, (h.gen hB' hw').init hXI, hXIb⟩
      gPre := fun hB' hw' => ⟨XP, (h.gen hB' hw').handlePre hXP, hXPb⟩
      gCD := fun hB' hw' => ⟨XC, (h.gen hB' hw').chDone hXC, hXCb⟩
      gRes := fun hB' hw' => ⟨XR, (h.gen hB' hw').resume hXR, hXRb⟩
      gPost := fun hB' hw' => ⟨XO, (h.gen hB' hw').handlePost hXO, hXOb⟩
      gFin := fun hB' hw' => ⟨XF, (h.gen hB' hw').finish hXF, hXFb⟩
      reqInit := le_rfl, reqPre := le_rfl, reqCD := le_rfl
      reqRes := le_rfl, reqPost := le_rfl, reqFin := le_rfl
      dsInit := ?_, dsPre := ?_, dsCD := ?_, dsRes := ?_, dsPost := ?_, dsFin := ?_
      fitsInit := h.fitsInit, fitsPre := h.fitsPre, fitsCD := h.fitsCD
      fitsRes := h.fitsRes, fitsPost := h.fitsPost, fitsFin := h.fitsFin
      reach := h.reach }
  · rw [hPinit] at hDI hOI ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOK_initN w h.hw0 M enc ccI FB HB dst _ Δ Q xI _ _ (σ := R.σ) _
      (lI [1] dst (1 + ccI.desLen rIn + 5)) DI ws.cAIn.decodeOut OI h.widthI h.layInit
      h.ΔInit hDI hOI hOIo (ws.cIn₁.encode x) x hIIx hDIx
  · intro n t snap s ht hn hs hR
    obtain ⟨P_out, OP, hPL, hPR, hOP, hOPL, hOPR⟩ := h.serPre n t s ht hn hR
    rw [hPpre] at hDP hOP ⊢
    dsimp only [rc, nativeRC2]
    have h0 := desSerOKG_preN w M enc A ccP FB HB dst _ Δ Q xP _ _ R.handlePre _
      (lP [0, 1] dst (ccP.desLen Cd.Q + 5)) DP (Cd.rdec t) (ws.game.decR t) ws.cCh.decodeOut
      P_out OP h.widthP h.layPre h.ΔPre hDP ((n + 1) + q₂ + 2) (n + q₂ + 2) (q₂ + 1)
      (by omega) (by omega) (by omega) snap s hs _ _ (hDPt t ht).2 (hDPt t ht).1
      hPL hPR hOP hOPL hOPR
    obtain ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h0
    refine ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
      fun tm htm v c' hpc hvD hvG => ?_⟩
    obtain ⟨hPre, o2, o3, hRel⟩ := h7 tm htm v c' hpc hvD hvG
    refine ⟨hPre, o2, o3, ?_⟩
    rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hRel
  · intro n snap s b hn hs hR
    obtain ⟨P_out, OC, hPC, hOC, hOCo⟩ := h.serCD n s b hn hR
    rw [hPcd] at hDC hOC ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOKG_cdN w M enc A ccC FB HB dst _ Δ Q xC _ _ R.chDone _
      (lC [0, 1] dst (ccC.desLen aOut + 5)) DC ws.cCh.decodeOut P_out OC h.widthC h.layCD
      h.ΔCD hDC (n + q₂ + 2) q₂ (by omega) (by omega) snap s hs _ b (hDCb b).2 (hDCb b).1
      hPC hOC hOCo
  · intro snap pv s t y ht hy hs hR
    obtain ⟨P_out, OR, hPR, hOR, hORo⟩ := h.serRes t pv s y ht hy hR
    rw [hPres] at hDR hOR ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOKG_resN w M enc A ccR FB HB dst _ Δ Q xR _ _ R.resume _
      (lR [0, 1, 2] dst (ccR.desLen rIn2 + 11)) DR (Cd.rdec t) (ws.game.decR t) P_out OR
      h.widthR h.layRes h.hdst2 h.ΔRes hDR (q₂ + 1) q₂ (by omega) (by omega) snap pv s hs
      _ y (hDRy y hy).2 (hDRy y hy).1 hPR hOR hORo
  · intro n t snap s ht hn hs hR
    obtain ⟨P_out, OO, hPO, hOO, hOOo⟩ := h.serPost n t s ht hn hR
    rw [hPpost] at hDO hOO ⊢
    dsimp only [rc, nativeRC2]
    have h0 := desSerOKG_handleN w M enc A ccO FB HB dst _ Δ Q xO _ _ R.handlePost _
      (lO [0, 1] dst (ccO.desLen Cd.Q + 5)) DO (Cd.rdec t) (ws.game.decR t) P_out OO
      h.widthO h.layPost h.ΔPost hDO n (by omega) snap s hs _ _ (hDOt t ht).2 (hDOt t ht).1
      hPO hOO hOOo
    obtain ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h0
    exact ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩
  · intro n snap s b y hy hn hs hR
    obtain ⟨P_out, OF, hPF, hOF, hOFo⟩ := h.serFin n s b y hy hn hR
    rw [hPfin] at hDF hOF ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOKG_fin2N w M enc A ccF FB HB dst _ Δ Q xF _ _ R.finish _
      (lF [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11)) DF ws.cOut.decodeOut P_out OF
      h.widthF h.layFin h.hdst2 h.ΔFin hDF n (by omega) snap s hs _ b y
      (hDFby b y hy).2 (hDFby b y hy).1 hPF hOF hOFo

end TwoStageNativeAssembly

end Computational.Proofs.WordRAM.Session.FsSimBase
