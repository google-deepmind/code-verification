/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall and PCCaps appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import f8SessQueryCode, fsSessQueryCode, dfSessQueryCode, and NatLeavesLt appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import SerNatOKP, nativeRC, initPCN, handlePCN, finishPCN, and CodecCode appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.NatFieldsFit

/-!
# Bit-Exact Native Phase `CodecCode`s, `fig8NativeRedCode`, and Code-Size Caps (`Session/Fig8PhaseCodecs`)

**Not trusted.** Completes the bit-exact native phase codec and transducer code-size layer for
`Fig8Slice` (and exports the shared 5/6-arm `Q` deserializers and untagged `R` serializer for
`OuterDFSlice`):

1. **5-arm (`Fig8G`) and 6-arm (`Fig8DFG`) game-query phase deserializers (§1)**:
   * `valFitsW_of_natLeavesFit_and_len`: every `adm` value satisfying `Ty.NatLeavesFit w` and
     `Fits w |layEnc v|` satisfies `ValFitsW w (aEnc ℓ Pt)` with zero clamping.
   * `assocSumCode`, `phaseDesAssoc5Code` (`78`-instruction 3× root sum reassociation), and
     `phaseDesAssoc6Code` (`104`-instruction 4× root sum reassociation), discharging `Phase.DesOK`
     for `(fig8SmCodec ℓ Pt).Q` and `(fig8SmCodecDF ℓ Pt).Q` on `natFieldsFit w` + `Fits w |encQ t|`
     queries.
2. **Shared untagged `(fig8SmCodec ℓ Pt).R` (`= (fig8SmCodecDF ℓ Pt).R`) native serializer (§2)**:
   * `TWrPost4` / `TSer4`: generalizes `TSerI` to allow 4 scratch words `[H, H + 4)` immediately
     above the heap `[HB, H)` while `fig8SerShiftPre` places the packed output stream at
     `regOut = regC = H + 4`, preserving `regHp = H` and `∀ a < H, mem' a = mem a` with zero heap
     growth.
   * `tblLookupCode` (`17` instructions, `9 * w + 9` steps) + `fig8StTailSer` / `fig8StSer` /
     `fig8SmRTSer`: serializes `Option fig8CtT`, `Option (smRrT (.prod lpubT PlainT))`, and
     `Option fig8StT` (walking `0 .. tc` on `.tbl (.opt fsRecvStT)` via `Tables.tblWord`) bit-for-bit
     identically to `NativeCodecs`, discharging `SpkExtCode.SerNatOKP` and
     `(gameOf _).decR q bs = Cd.rdec q r` on both `Fig8G` and `Fig8DFG` (including `.inl none` on
     all queries `q`).
3. **1-stage `CodecCode`s (`fig8SmCodecCode`, `fig8SmDFCodecCode`) and `fig8NativeRedCode` (§3)**:
   * Concrete `CodecCode`s and `nativeRC` wrapper with `+ 2 ^ 25` fuel slack and `.cr` cap
     `2 ^ 28 * (q + 2)`, plus `phaseOverhead` bounds.
4. **`SmallP` / `CodecSmall` / `PCCaps` and `QueryW` / `QueryL` / `QueryR` caps (§4)**:
   * Discharges `CodecSmall N` and `PCCaps N _ _` (`wideSum N = 0`) for `initPCN`, `handlePCN`, and
     `finishPCN` on `fig8SmCodecCode` / `fig8SmDFCodecCode`, together with `QueryW N`, `QueryL 4225`,
     and `QueryR 7` / `QueryR 32` on `ckaSessQueryCode`, `prngSessQueryCode`, `fsSessQueryCode`,
     `f8SessQueryCode`, and `dfSessQueryCode` for direct closure with
     `Fig8AstOps.sess_compileRedB_descBits_lt_two_pow_48`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header PartyState)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMBinOp
  RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMProgram WireCodec instBitCodecDDHState
  instBitCodecPartyState instBitCodecRatchetReceiverState instBitCodecRatchetSenderState
  instBitCodecSMRecvResult natToBits nativeGameCodecR packBits unpackWords wordBits wordsFor
  writeWords)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicGroupOp AtomicSort AtomicSpqrKemOp AtomicSymOp BV256 Comp CostedReduction
  Expr FSAEADTag GameCodec Iface Ops PlainT PtT SMTag SMTagDF Sig SigCodec Ty UniformSamplerTag Var
  atomicFig8Ops atomicSessionOps atomicSig bits boolToParty ckaStOfV ckaStT ckaTargetIface emptyOps
  fig8CtOfV fig8CtT fig8CtV fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT
  fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lctV lpubOfV lpubT
  lpubV partyToBool prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_list lawfulBitCodec_nat
  lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum lawfulBitCodec_unit
  lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_qSeg1 sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP fin_le offs_cons
  smallP_append sp_binAdd sp_binSub sp_boxCS sp_boxSC sp_boxSS sp_branch sp_constFin sp_copyFin
  sp_iteHead sp_jump sp_lenTail sp_payloadCopy sp_projFin sp_sumHead sp_takeTail sp_tconstTail
  sp_tsetTail varSlot_le wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps
  compilePhase_caps_op redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_finLoad sp_heapBase sp_pairLoad
  sp_serPre sp_stStore)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFPost DesFPre SerFOK SerFPre desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseProg
  ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen codeBin codeCaseOpt codeLet
  codeTern codeUn compileExpr exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW asmExtLC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.Interface (Repr Slots ValFitsW cellPtr compSize numRegs
  regFp regHp tblWord trieFind triePathBelow)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB DetB.queries QFree QFree.append
  QFree.cons det_ite_false det_ite_true det_of det_seq det_straight det_vac noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desOptArmP desProdP1 desProdP2
  desRestoreR desSumArmP)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn navCode navCode_data navCode_safe
  navFrom navFrom_append navIn_append navStep navSteps rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit qfree_navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK SerOK SerPre finLoadCode fits_mono
  pairLoadCode regC regLen regOut regSt regT regX serPreCode stStoreCode)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length
  sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Safe SafeAll constR
  exec execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regD regQ unpackWords_writeWords_packBits
  writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead_length payloadCopy_length
  sumHead_length)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Common renaming det_seq → det_seq_block
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (codeFoldrB fillBody fillBody_length
  foldrBLen foldrBReq foldrEntry foldrEntry_length foldrFillPre foldrFillPre_length foldrPost
  foldrPost_length initDW initDW_length)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (lenTail takeTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (Src addOp binFin box2 boxFin constFin
  copyFin copyFin_length projFin subOp varSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tblWord_fin tconstTail_length
  trieFind_step triePathBelow_le triePathBelow_step tsetTail_length)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey
  lawful_libsignalMsgPublicPart lawful_party lawful_publicKey lawful_via)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_of_le_w fits_one lenR_ne loopC_parts
  packBits_length_mono wrConstOK)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords writeWords_self
  writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.Code (baseFin blobLen cpBit cpBit_length cpFrame
  cpFrameLen cpFrame_length cpN cpN_length loopC loopC_length maxCode putBit putBit_length putD
  rdBase rdBase_length rdBit rdFix rdFix_length rdNat rdNatBody rdNatBody_length rdNat_length
  wrBlob wrBlob_length wrConst wrConst_length wrNat wrNat_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptCode ndesProd ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndes_desFOKN' wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode nwCode_length nwP)
open Computational.Proofs.WordRAM.Native.DesI (NDesI NScratch ndesBase ndesBool ndesFix ndesNat
  ndesUnit nscr_ne)
open Computational.Proofs.WordRAM.Native.DesList (ndesList ndesListCode nlB1 nlB2 nlPre)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size WrPost WrPre)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nserBase nserBool nserNat
  nserOpt nserPrefixed nserProd nserSum nserUnit nserPre_after_nav nserPre_after_post nwSerCode
  nwSerCode_length nwSerPost nwSerPost_facts nwSerPost_length nwSerPost_safe nwSerPre
  nwSerPre_facts nwSerPre_length nwSerPre_safe qfree_wrConst qfree_wrConstSeq
  serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ wrConstSeq wrConstSeq_length
  wrConstSeq_ok wrPost_data wrPost_trans wrPre_after_post wrPre_goto wrPre_mono)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc
  sLay_fsSendSt_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc spqrCod_adm
  symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (bitCodec_fig8Ct bitCodec_lpub
  ckaChalPrefix ckaChalSer curveOpDomSer encode_boolToParty fig8SmChalPrefix fig8SmChalSer
  fig8SmDFChalPrefix fig8SmDFChalSer flatSer flatSer_bits flatSer_time_le flatTimeConst
  fsaeadChalPrefix fsaeadHeaderChalSer grpOpDomSer prefixedFlatSer prngChalPrefix prngChalSer
  ptDecDomSer ptEncDomSer regQ_ge13 sEnc_eq_aEnc samplePtDomSer sessDomSer sessOpFlat
  sessOpTagBits sessOpTagBits_eq spqrFlatOpDomSer spqrOpFlat symOpDomSer tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data goto_pc spec_branch)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_ramStep_of_ramStepWithin
  obind_pure_some runIn runInK runIn_eq_ite)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec CodeSpec)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (NDesCap clampNat clampNat_eq_self
  clampRegCode codeQueryNPost codeQueryNPost_length crPostExpr dfChalQC dfSessQueryCode f8ChalQC
  f8ChalQC_at f8SessQueryCode f8SessQueryCode_at fig8CapNat fig8Cod_adm_ne_cr fig8CrRawT
  fig8CrRawT_adm fig8DFCod_adm_ne_cr fsCapNat fsChalQC fsChalQC_at fsSessQueryCode
  fsSessQueryCode_at mkNativeChalQueryCodeCap mkNativeChalQueryCodeCap_at ndesListCap ndesNatCap
  ndesOptCap ndesProdCap ndesSumCap sLayPtCap sLayPtDesCodeCap sLayPtDesCodeCap_length
  sLayPtDesLenCap valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps inlOpsC inlOpsE
  isSamplePt liftSessBaseRed noSamp ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaSessQueryCode
  mkNativeChalQueryCode mkSessPrimTagCode mkSessQueryCodeOfChal prngSessQueryCode
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessBaseSampCode_L sessBaseSampCode_W
  sessPureExtCode sessPureExtCode_extL sessPureExtCode_extWOp sessPureOpW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmDFWireBij fig8SmWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.FsWireSurj (lctOfV_lctV)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre finishPCN
  handlePCN initPCN nativeRC regLen_eq_regQ regLen_ge13 serNatOKP_of_flatSer)

namespace Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs

/-! ## 1. Register non-interference (`noWriteReg`), `det_loop_sum`, and 5/6-arm `Q` deserializers -/

section NoWriteAndLoop

/-- Syntactic check that `instr` never writes register `reg`. -/
@[expose] def noWriteReg {r : Nat} (reg : Fin r) : RAMInstr r → Bool
  | .const d _ => d != reg
  | .copy d _ => d != reg
  | .bin _ d _ _ => d != reg
  | .load d _ => d != reg
  | .store _ _ => true
  | .jump _ => true
  | .branch _ _ => true
  | .rand d _ => d != reg
  | .query _ _ d1 d2 => (d1 != reg) && (d2 != reg)
  | .macro _ _ _ d1 d2 => (d1 != reg) && (d2 != reg)
  | .halt _ _ => true

private theorem ramStep_reg_eq_of_noWrite {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {c c' : RAMCfg r}
    {reg : Fin r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr) (hnw : noWriteReg reg instr = true)
    (hs : MainSecurity.RAMStep.next c' ∈ support (MainSecurity.ramStep (spec := spec) w M p c)) :
    c'.data.regs reg = c.data.regs reg := by
  unfold MainSecurity.ramStep at hs
  rw [hp] at hs
  cases instr with
  | const d v =>
      simp only [noWriteReg, bne_iff_ne] at hnw
      dsimp only at hs
      split_ifs at hs
      · simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
        subst hs
        simp [RAMData.set, Ne.symm hnw]
      · simp at hs
  | copy d s =>
      simp only [noWriteReg, bne_iff_ne] at hnw
      dsimp only at hs
      simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
      subst hs
      simp [RAMData.set, Ne.symm hnw]
  | bin f d i j =>
      simp only [noWriteReg, bne_iff_ne] at hnw
      dsimp only at hs
      split_ifs at hs
      · simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
        subst hs
        simp [RAMData.set, Ne.symm hnw]
      · simp at hs
  | load d a =>
      simp only [noWriteReg, bne_iff_ne] at hnw
      dsimp only at hs
      simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
      subst hs
      simp [RAMData.set, Ne.symm hnw]
  | store a s =>
      dsimp only at hs
      simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
      subst hs; rfl
  | jump t =>
      dsimp only at hs
      simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
      subst hs; rfl
  | branch cnd t =>
      dsimp only at hs
      simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hs
      subst hs; rfl
  | rand d s =>
      simp only [noWriteReg, bne_iff_ne] at hnw
      dsimp only at hs
      obtain ⟨v, -, hv⟩ := (mem_support_bind_iff _ _ _).1 hs
      split_ifs at hv
      · simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hv
        subst hv
        simp [RAMData.set, Ne.symm hnw]
      · simp at hv
  | query ptr len d1 d2 =>
      simp only [noWriteReg, Bool.and_eq_true, bne_iff_ne] at hnw
      dsimp only at hs
      split_ifs at hs
      · split at hs
        · simp at hs
        · obtain ⟨ans, -, hans⟩ := (mem_support_bind_iff _ _ _).1 hs
          split_ifs at hans
          · simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hans
            subst hans
            simp [Ne.symm hnw.2]
          · simp at hans
      · simp at hs
  | «macro» id ptr len d1 d2 =>
      simp only [noWriteReg, Bool.and_eq_true, bne_iff_ne] at hnw
      dsimp only at hs
      split_ifs at hs
      · obtain ⟨ob, -, hob⟩ := (mem_support_bind_iff _ _ _).1 hs
        rcases ob with _ | bits
        · simp at hob
        · dsimp only at hob
          split_ifs at hob
          · simp only [support_pure, Set.mem_singleton_iff, MainSecurity.RAMStep.next.injEq] at hob
            subst hob
            simp [Ne.symm hnw.2]
          · simp at hob
      · simp at hs
  | halt ptr len =>
      dsimp only at hs
      split_ifs at hs <;> simp at hs

/-- Any region run over a `BlockAt p o blk` whose instructions satisfy `noWriteReg reg` leaves
`regs reg` unchanged. -/
theorem runIn_reg_eq_of_noWrite {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o T : Nat} {blk : List (RAMInstr r)}
    {reg : Fin r} (hblk : BlockAt p o blk) (hnw : blk.all (noWriteReg reg) = true) :
    ∀ (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + blk.length) T c) →
        c'.data.regs reg = c.data.regs reg := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    rw [runIn_eq_ite] at hc'
    split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hcont⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
          dsimp only [runInK] at hcont
          split_ifs at hcont with hlt
          · have hk : c.pc - o < blk.length := by omega
            have hp : p[c.pc]? = some (blk[c.pc - o]'hk) := by
              simpa [show o + (c.pc - o) = c.pc by omega, List.getElem?_eq_getElem hk] using
                hblk (c.pc - o) hk
            have hi : noWriteReg reg (blk[c.pc - o]'hk) = true :=
              List.all_eq_true.1 hnw _ (List.getElem_mem hk)
            have hs0 := (mem_support_ramStep_of_ramStepWithin w M T p c c₁ hs).1
            have hstep := ramStep_reg_eq_of_noWrite hp hi hs0
            exact (ih (T - c₁.time) (by omega) c₁ rfl c' hcont).trans hstep
          · simp at hcont
      | halt _ _ => simp [runInK] at hcont
      | fault => simp [runInK] at hcont
    · simp at hc'
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'; rfl

/-- Upgrade a `DetB` contract with `c'.data.regs reg = c.data.regs reg` when `blk` never writes
`reg`. -/
theorem det_keep_reg {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o t : Nat} {blk : List (RAMInstr r)}
    {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop}
    {reg : Fin r} (hblk : BlockAt p o blk) (hnw : blk.all (noWriteReg reg) = true)
    (hd : DetB (spec := spec) w M p o blk.length Pre g Q t) :
    DetB (spec := spec) w M p o blk.length Pre g
      (fun c c' => Q c c' ∧ c'.data.regs reg = c.data.regs reg) t := by
  refine det_of ⟨hd.run, fun c hpre c' hc' => ?_⟩
  obtain ⟨⟨h1, rfl, hq⟩, ht⟩ := hd.post c hpre c' hc'
  have hrun := hd.run c hpre (c.time + t) le_rfl
  have hsup : some (g c) ∈ support (runIn (spec := spec) w M p o (o + blk.length) (c.time + t) c) := by
    rw [hrun]; simp
  exact ⟨⟨h1, hq, runIn_reg_eq_of_noWrite hblk hnw c (g c) hsup⟩, ht⟩

/-- Deterministic exit configuration of `K` counted loop iterations with per-step body `gB k`. -/
@[expose] def loopGSum {r : Nat} (o e : Nat) (gB : Nat → RAMCfg r → RAMCfg r) :
    Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopGSum o e gB k (goto (gB k (goto c (o + 1))) o)

/-- Additive time bound of `K` counted loop iterations where step `k + 1` takes `tB k` steps. -/
@[expose] def loopTSum (tB : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (tB k + 2) + loopTSum tB k

/-- Model of a counted loop with per-iteration body model `fB k`. -/
@[expose] def loopModelSum {ι : Type} {spec : OracleSpec ι} {r : Nat} (o e : Nat)
    (fB : Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))
  | 0, c => pure (some (goto c e))
  | k + 1, c =>
      Computational.Proofs.WordRAM.RamLib.Run.obind (fB k (goto c (o + 1)))
        (fun c' => loopModelSum o e fB k (goto c' o))

private theorem loopModelSum_det {ι : Type} {spec : OracleSpec ι} {r : Nat} (o e : Nat)
    (gB : Nat → RAMCfg r → RAMCfg r) :
    ∀ (K : Nat) (c : RAMCfg r),
      loopModelSum (spec := spec) o e (fun k c => pure (some (gB k c))) K c =
        pure (some (loopGSum o e gB K c))
  | 0, _ => rfl
  | k + 1, c => by
      simp only [loopModelSum, obind_pure_some, loopGSum]
      exact loopModelSum_det o e gB k _

/-- Variable-time deterministic counted loop (`DetB`). -/
theorem det_loop_sum {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : Nat → RAMCfg r → RAMCfg r} {tB : Nat → Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (gB k)
      (fun _ c' => Inv k c') (tB k))
    (K : Nat) :
    DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopGSum o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (loopTSum tB K) := by
  suffices hS : BlockSpec (spec := spec) w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c')
      (loopTSum tB K) (loopModelSum o (o + lb + 2) (fun k c => pure (some (gB k c))) K) by
    exact det_of (hS.congr_f (fun c _ => loopModelSum_det o (o + lb + 2) gB K c))
  induction K with
  | zero =>
      have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
        (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1)
        (fun _ _ _ h => h) le_rfl
      have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
        (fun c c' ⟨hc, h0'⟩ h => by
          rw [h, hcnd0 c hc h0']; simp only [ite_true, goto_pc, InR]; omega)
      refine (h1.mono (fun _ h => h) ?_ (by simp [loopTSum])).congr_f ?_
      · rintro c c' ⟨hc, h0'⟩ rfl
        rw [hcnd0 c hc h0']
        exact ⟨by simp; omega, hInv 0 c _ h0'⟩
      · rintro c ⟨hc, h0'⟩
        simp [loopModelSum, hcnd0 c hc h0']
  | succ K ih =>
      have hBk : BlockSpec (spec := spec) w M p (o + 1) lb (Inv (K + 1))
          (fun _ c' => Inv K c') (tB K) (fun c => pure (some (gB K c))) :=
        (hB K).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
      have hBJ := jumpAfter hBk hj (by simp only [InR]; omega)
      have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ ih
        (fun _ _ _ h => by obtain ⟨h1, c'', h2, rfl⟩ := h; exact ⟨h1, hInv K c'' o h2⟩)
      have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
        (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1)
        (fun _ _ _ h => h) le_rfl
      refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_ ?_
      · rintro c _ ⟨hc, hK⟩ rfl
        rw [hcndS K c hc hK]
        exact ⟨by simp, hInv _ c _ hK⟩
      · rintro c ⟨hc, hK⟩
        simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some, loopModelSum]
      · rintro _ _ _ ⟨_, -, _, -, h⟩
        exact h
      · simp only [loopTSum]; omega

end NoWriteAndLoop

section FlatSerNoWriteRI

private theorem navSteps_noWrite_rI : ∀ π : List Bool, (navSteps π).all (noWriteReg rI) = true
  | [] => rfl
  | false :: π => navSteps_noWrite_rI π
  | true :: π => navSteps_noWrite_rI π

private theorem navCode_noWrite_rI (π : List Bool) : (navCode π).all (noWriteReg rI) = true :=
  navSteps_noWrite_rI π

private theorem putBit_regQ_noWrite_rI (e : Bool) (o : Nat) :
    (putBit rC regQ e o).all (noWriteReg rI) = true := by
  cases e <;> rfl

private theorem wrConst_regQ_noWrite_rI (b : Bool) (o : Nat) :
    (wrConst regQ b o).all (noWriteReg rI) = true := by
  cases b <;> rfl

private theorem wrNat_regQ_noWrite_rI (o : Nat) :
    (wrNat regQ o).all (noWriteReg rI) = true :=
  rfl

private theorem wrBlob_regQ_noWrite_rI (o : Nat) :
    (wrBlob regQ o).all (noWriteReg rI) = true :=
  rfl

private theorem iteC_noWrite_rI (cnd : RAMCond numRegs) (o : Nat)
    (E T : Nat → List (RAMInstr numRegs))
    (hE : ∀ o', (E o').all (noWriteReg rI) = true)
    (hT : ∀ o', (T o').all (noWriteReg rI) = true) :
    (iteC cnd o E T).all (noWriteReg rI) = true := by
  simp only [iteC, List.all_cons, List.all_append, noWriteReg, hE, hT, Bool.and_self]

/-- `flatSer` with `lenR = regQ` never writes register `rI` (`r6`). -/
theorem flatSer_noWrite_rI {S : Sig} [SigCodec S] {w : Nat} :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : Nat),
      ((flatSer (w := w) regQ_ge13 t ht π).code o).all (noWriteReg rI) = true
  | .base _, _, π, o => by
      rw [flatSer, nserBase, List.all_append, navCode_noWrite_rI, Bool.true_and,
        List.all_cons, wrBlob_regQ_noWrite_rI]
      rfl
  | .unit, _, _, _ => rfl
  | .bool, _, π, o => by
      rw [flatSer, nserBool, List.all_append, navCode_noWrite_rI, Bool.true_and,
        List.all_cons, putBit_regQ_noWrite_rI]
      rfl
  | .nat, _, π, o => by
      rw [flatSer, nserNat, List.all_append, navCode_noWrite_rI, Bool.true_and,
        List.all_cons, wrNat_regQ_noWrite_rI]
      rfl
  | .opt t, ht, π, o => by
      rw [flatSer, nserOpt, List.all_append, navCode_noWrite_rI, Bool.true_and]
      exact iteC_noWrite_rI _ _ _ _
        (fun o' => by
          rw [List.all_append, wrConst_regQ_noWrite_rI,
            flatSer_noWrite_rI t ht (π ++ [false]) _]
          rfl)
        (fun o' => wrConst_regQ_noWrite_rI false o')
  | .prod t u, ht, π, o => by
      rw [flatSer, nserProd, List.all_append,
        flatSer_noWrite_rI t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o,
        flatSer_noWrite_rI u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _]
      rfl
  | .sum t u, ht, π, o => by
      rw [flatSer, nserSum, List.all_append, navCode_noWrite_rI, Bool.true_and, List.all_cons,
        show noWriteReg rI (.load rT rX) = true from rfl, Bool.true_and]
      exact iteC_noWrite_rI _ _ _ _
        (fun o' => by
          rw [List.all_append, wrConst_regQ_noWrite_rI,
            flatSer_noWrite_rI u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _]
          rfl)
        (fun o' => by
          rw [List.all_append, wrConst_regQ_noWrite_rI,
            flatSer_noWrite_rI t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _]
          rfl)
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

end FlatSerNoWriteRI

section PhaseDes

private theorem natLeavesLt_of_natLeavesFit {S : Sig} {w : ℕ} :
    ∀ (t : Ty S), t.NoTbl → ∀ (v : t.denote),
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w t v →
        NatLeavesLt (2 ^ w) t v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hv => hv
  | .opt _, _, none, _ => trivial
  | .opt t, h, some a, hv => natLeavesLt_of_natLeavesFit t h a hv
  | .prod t u, h, (a, b), hv =>
      ⟨natLeavesLt_of_natLeavesFit t h.1 a hv.1, natLeavesLt_of_natLeavesFit u h.2 b hv.2⟩
  | .sum t _, h, .inl a, hv => natLeavesLt_of_natLeavesFit t h.1 a hv
  | .sum _ u, h, .inr b, hv => natLeavesLt_of_natLeavesFit u h.2 b hv
  | .list t, h, _, hv => fun x hx => natLeavesLt_of_natLeavesFit t h x (hv x hx)
  | .tbl _, h, _, _ => h.elim

/-- Every table-free value satisfying `Ty.NatLeavesFit w` whose `sLayPt` bit encoding fits in `< 2 ^ w`
bits satisfies `ValFitsW w (aEnc ℓ Pt)` with zero clamping. -/
theorem valFitsW_of_natLeavesFit_and_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w t v →
      Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        ValFitsW w (aEnc ℓ Pt) t v := by
  intro t h v hnf hlen
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hcapFit : Fits w (2 ^ w - 1) := by unfold Fits; omega
  have hsucc : (2 ^ w - 1) + 1 = 2 ^ w := by omega
  have hnl : NatLeavesLt ((2 ^ w - 1) + 1) t v := hsucc.symm ▸ natLeavesLt_of_natLeavesFit t h v hnf
  have heq := clampNat_eq_self (capNat := 2 ^ w - 1) t h v hnl
  exact heq ▸ valFitsW_clampNat hcapFit t h v hlen

private theorem keep_regFp_regSt :
    ∀ i : Fin numRegs, (i = regFp ∨ i = regSt) →
      ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rintro i (rfl | rfl) <;> decide

/-- `sLayPt_desFOKN` preserving both `regFp` and `regSt` (`r1` and `r15`). -/
theorem sLayPt_desFOKN_fpSt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (fun i => i = regFp ∨ i = regSt) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) :=
  ndes_desFOKN' (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (fun i => i = regFp ∨ i = regSt) _ nwRegs_regC_regQ regX_ne_regHp
    keep_regFp_regSt
    (fun _ v ⟨hbs, hvf⟩ => ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hc

/-- Convert `DesFOKN` at `off = regQ` into `Codec.DesFOK` by prepending `[.const regQ 0]`. -/
theorem desFOK_of_desFOKN_zero {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (_hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (hc0 : BlockAt p o [.const regQ 0])
    (hN : DesFOKN (spec := spec) w M enc p (o + 1) len hb regC regQ regT regX
      (fun i => i = regFp ∨ i = regSt) t tD In) :
    DesFOK (spec := spec) w M enc p o (1 + len) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) t (fun n => 1 + tD n) In := by
  intro bs v hin
  obtain ⟨g, hg⟩ := hN [] bs v hin
  have h0 : Fits w 0 := Nat.two_pow_pos w
  have hA := block_mono (straight_spec (spec := spec) w M p [.const regQ 0] o hc0)
    (Pre' := DesFPre w hb regC regT (1 + tD bs.length) bs)
    (Post' := fun c c' => c' = execs [.const regQ 0] c ∧
      DesFPre w hb regC regT (1 + tD bs.length) bs c)
    (fun _ _ _ => by simp [SafeAll, Safe, h0])
    (fun _ _ _ hc _ h' => ⟨h', hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq_block hA hg ?_) (fun _ _ h => h) ?_ le_rfl⟩
  · rintro c - - - ⟨-, hT, hW, hpk, h0b, hhb, hF⟩
    refine ⟨?_, ?_, ?_, ?_, h0b, ?_, ?_⟩
    · simp [exec, RAMData.set, regQ]
    · simpa [exec, RAMData.set, regQ, regT] using hT
    · simpa [exec, RAMData.set, regQ, regC] using hW
    · simpa [exec, RAMData.set, regQ, regC, regHp] using hpk
    · simpa [exec, RAMData.set, regQ, regHp] using hhb
    · have hF' : Fits w (c.data.regs regHp + tD bs.length) := fits_mono (by omega) hF
      simpa [exec, RAMData.set, regQ, regHp] using hF'
  · rintro c c'' - - - ⟨-, rfl, hR, hle, hle', hbelow, hq, hK⟩
    refine ⟨hR, by simpa [exec, RAMData.set, regQ, regHp] using hle, ?_, fun a ha => ?_,
      by simpa [exec] using hq, fun i hi => ?_⟩
    · have hle0 : (g (execs [.const regQ 0] c)).data.regs regHp ≤
          c.data.regs regHp + tD bs.length := by
        simpa [exec, RAMData.set, regQ, regHp] using hle'
      dsimp only
      omega
    · rw [hbelow a (by simpa [exec, RAMData.set, regQ, regHp] using ha)]
      rfl
    · rw [hK i hi]
      rcases hi with rfl | rfl <;> rfl

/-- Phase deserializer block (`desPrologue ++ [.const regQ 0] ++ sLayPtDesCode`). -/
@[expose] def phaseDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++ sLayPtDesCode w hw t h (o + 4))

@[expose] def phaseDesLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : Nat :=
  4 + sLayPtDesLen w hw t h

theorem phaseDesCode_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o).length =
      phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw t h := by
  simp [phaseDesCode, phaseDesLen, desPrologue, sLayPtDesCode_length]; omega

/-- Closed `Phase.DesOK` for `phaseDesCode` on any `adm` type `t`. -/
theorem phaseDesCode_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb T t In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hF0 := desFOK_of_desFOKN_zero (spec := spec) hw h0
    (sLayPt_desFOKN_fpSt (spec := spec) hw hPt t ha M p (o + 4) hb hdes)
  have hF : DesFOK (spec := spec) w M (aEnc ℓ Pt) p (o + 3)
      (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) t
      (fun n => 1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w n) In :=
    fun bs v hv => hF0 bs v ⟨(hIn bs v hv).1, (hIn bs v hv).2.1⟩
  have hOut := DesFOK.toDesOK (spec := spec) (T := T - 3) hpro hF (Or.inr rfl)
    (fun bs v hv => by have := (hIn bs v hv).2.2; omega)
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
      4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega,
    show 3 + (T - 3) = T by omega] using hOut

/-- Right-reassociate `(α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)`. -/
@[expose] def assocSumVal {α β γ : Type} : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

/-- In-heap pointer reassociator converting `Repr (.sum (.sum A B) C) v` in `regX` into
`Repr (.sum A (.sum B C)) (assocSumVal v)` in `regX` (allocating `≤ 4` words at `regHp`). -/
@[expose] def assocSumInrArm : List (RAMInstr numRegs) :=
  [.store regHp rONE, .bin .add rD regHp rONE, .store rD regX, .copy regX regHp,
   .bin .add regHp rD rONE]

@[expose] def assocSumInlInrArm : List (RAMInstr numRegs) :=
  [.bin .add rD regX rONE, .load rN rD, .store regHp rZ, .bin .add rD regHp rONE, .store rD rN,
   .bin .add rT rD rONE, .store rT rONE, .bin .add rD rT rONE, .store rD regHp, .copy regX rT,
   .bin .add regHp rD rONE]

@[expose] def assocSumInlArm (o' : Nat) : List (RAMInstr numRegs) :=
  [.bin .add rD regX rONE, .load regX rD, .load rT regX] ++
    iteC (.eq rT rZ) (o' + 3) (fun _ => assocSumInlInrArm) (fun _ => [])

@[expose] def assocSumCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .load rT regX] ++
    iteC (.eq rT rZ) (o + 3) (fun _ => assocSumInrArm) assocSumInlArm

theorem assocSumCode_length (o : Nat) : (assocSumCode o).length = 26 := by
  simp [assocSumCode, assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC]

private theorem assocSum_det {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} (o hb : Nat) (A B C : Ty S) (v : ((A.sum B).sum C).denote)
    (hc : BlockAt p o (assocSumCode o)) :
    ∃ g, DetB (spec := spec) w M p o 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      g
      (fun c c' =>
        Repr w enc hb (c'.data.regs regHp) c'.data.mem (.sum A (.sum B C)) (assocSumVal v)
          (c'.data.regs regX) ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + 4 ∧
        (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
        c'.queries = c.queries ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regSt = c.data.regs regSt)
      26 := by
  obtain ⟨hpre, hite⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rONE 1, .const rZ 0, .load rT regX]).length = 3)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have h1fit : Fits w 1 := fits_one hw
  have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  have hP := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rONE 1, .const rZ 0, .load rT regX] o hpre) (rfl : _ = 3)).mono'
    (Pre' := fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
        (c.data.regs regX) ∧
      0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
    (Q' := fun c c' => c' = execs [.const rONE 1, .const rZ 0, .load rT regX] c) (t' := 3)
    (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
    (fun _ _ _ _ => rfl) le_rfl
  have hNQ := noQ_of_block hc (qfree_lit rfl : QFree (assocSumCode o))
  rw [assocSumCode_length] at hNQ
  rcases v with (va | vb) | vc
  · have hELen : assocSumInrArm.length = 5 := rfl
    rw [hELen] at hT
    obtain ⟨hIpre, hIite⟩ := blockAt_app hT
      (rfl : ([RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX]).length = 3)
    obtain ⟨hIbr, hIj, _, hIT⟩ := iteC_parts hIite
    have hIT0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hIT)
      (rfl : ([] : List (RAMInstr numRegs)).length = 0)).mono'
      (Pre' := fun _ => True) (Q' := fun c c' => c'.data = c.data) (t' := 0)
      (fun _ _ => trivial) (fun _ _ _ _ => rfl) le_rfl
    have hI2 := det_ite_true (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rZ = 0)
      hIbr hIj hIT0
      (fun d _ ⟨hT0, hZ0⟩ => by simp [condHolds, hT0, hZ0])
      (fun _ _ _ => trivial)
    have hI1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX] _ hIpre) (rfl : _ = 3)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl (.inl va))
          (d.data.regs regX) ∧ Fits w (d.data.regs regHp + 4))
      (Q' := fun d d' => d' = execs [.bin .add rD regX rONE, .load regX rD, .load rT regX] d)
      (t' := 3)
      (fun d ⟨h1, _, hR, hF⟩ => by
        have hxH := hR.2.2.1
        have hf1 : Fits w (d.data.regs regX + 1) := fits_mono (by omega) hF
        simp only [regX] at hf1
        simp [SafeAll, Safe, RAMBinOp.eval, regX, rONE, h1, hf1])
      (fun _ _ _ _ => rfl) le_rfl
    have hInl := det_seq hI1 hI2 (fun d _ ⟨h1, hZ, hR, _⟩ rfl => by
      have htag : d.data.mem (d.data.mem (d.data.regs regX + 1)) = 0 := hR.2.2.2.2.2.2.2.1
      simp only [regX] at htag
      refine ⟨?_, ?_⟩
      · simp [exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, rT, h1, htag]
      · simp [exec, RAMData.set, regX, rD, rZ, rT, hZ])
    have hInl' := DetB.len_eq
      (len' := (assocSumInlArm
        (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
          assocSumInrArm.length + 2)).length)
      hInl (by simp [assocSumInlArm, iteC]; omega)
    have hOuter := det_ite_true (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl (.inl va))
          (d.data.regs regX) ∧ Fits w (d.data.regs regHp + 4))
      hbr hj hInl'
      (fun d _ ⟨hT0, _, hZ0, _⟩ => by simp [condHolds, hT0, hZ0])
      (fun _ _ ⟨_, h1, hZ, hR, hF⟩ => ⟨h1, hZ, hR, hF⟩)
    have hFull := DetB.len_eq (len' := 26) (det_seq hP hOuter (fun c _ ⟨hR, _, _, hF⟩ rfl => by
        have htag0 : c.data.mem (c.data.regs regX) = 0 := hR.2.2.2.1
        simp only [regX] at htag0
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [exec, RAMData.set, regX, rONE, rZ, rT, htag0]
        · simp [exec, RAMData.set, rONE, rZ, rT]
        · simp [exec, RAMData.set, rONE, rZ, rT]
        · simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR
        · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hF))
      (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])
    refine ⟨_, det_of ⟨(hFull.mono' (Q' := fun _ _ => True) (t' := 26)
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)).run,
      fun c ⟨hpc, hpre0⟩ c1 hc1 => ?_⟩⟩
    have hq := DetB.queries hFull hNQ hpc hpre0
    obtain ⟨⟨hpc', hc1Eq, _, _, hdata⟩, _⟩ := hFull.post c ⟨hpc, hpre0⟩ c1 hc1
    obtain ⟨hR0, _, _, _⟩ := hpre0
    have hdMem : (goto (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX]
        (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c)
          (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
            assocSumInrArm.length + 2)))
        (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
          (assocSumInrArm.length + 2 +
            (assocSumInlArm
              (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
                assocSumInrArm.length + 2)).length))).data.mem = c.data.mem := rfl
    have hdHp : (goto (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX]
        (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c)
          (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
            assocSumInrArm.length + 2)))
        (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
          (assocSumInrArm.length + 2 +
            (assocSumInlArm
              (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
                assocSumInrArm.length + 2)).length))).data.regs regHp = c.data.regs regHp := by
      simp [exec, goto, regHp, regX, rD, rONE, rZ, rT]
    have hdX : (goto (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX]
        (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c)
          (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
            assocSumInrArm.length + 2)))
        (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
          (assocSumInrArm.length + 2 +
            (assocSumInlArm
              (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
                assocSumInrArm.length + 2)).length))).data.regs regX =
        c.data.mem (c.data.regs regX + 1) := by
      simp [exec, RAMBinOp.eval, goto, regX, rD, rONE, rZ, rT]
    refine ⟨⟨hpc', ?_, ?_, ?_, ?_, (congrArg RAMCfg.queries hc1Eq).trans hq, ?_, ?_⟩, by omega⟩
    · have hdataMem : c1.data.mem = c.data.mem := (congrArg RAMData.mem hdata).trans hdMem
      have hdataHp : c1.data.regs regHp = c.data.regs regHp :=
        (congrArg (fun d => d.regs regHp) hdata).trans hdHp
      have hdataX : c1.data.regs regX = c.data.mem (c.data.regs regX + 1) :=
        (congrArg (fun d => d.regs regX) hdata).trans hdX
      rw [hdataMem, hdataHp, hdataX]
      have hsub := hR0.2.2.2.2
      exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩
    · rw [hdata]; simp [exec, goto, regHp, rONE, rZ, rT, rD, regX]
    · rw [hdata]; simp [exec, goto, regHp, rONE, rZ, rT, rD, regX]
    · intro a _; rw [hdata]; rfl
    · rw [hdata]; simp [exec, goto, regFp, rONE, rZ, rT, rD, regX]
    · rw [hdata]; simp [exec, goto, regSt, rONE, rZ, rT, rD, regX]
  · have hELen : assocSumInrArm.length = 5 := rfl
    rw [hELen] at hT
    obtain ⟨hIpre, hIite⟩ := blockAt_app hT
      (rfl : ([RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX]).length = 3)
    obtain ⟨hIbr, hIj, hIE, _⟩ := iteC_parts hIite
    have hIE0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      assocSumInlInrArm _ hIE) (rfl : _ = 11)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        0 < d.data.regs regX ∧ d.data.regs regX + 2 ≤ d.data.regs regHp ∧
        Fits w (d.data.regs regHp + 4))
      (Q' := fun d d' => d' = execs assocSumInlInrArm d) (t' := 11)
      (fun d ⟨h1, _, _, hxH, hF⟩ => by
        have hfX1 : Fits w (d.data.regs regX + 1) := fits_mono (by omega) hF
        have hfH1 : Fits w (d.data.regs regHp + 1) := fits_mono (by omega) hF
        have hfH2 : Fits w (d.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
        have hfH3 : Fits w (d.data.regs regHp + 1 + 1 + 1) := fits_mono (by omega) hF
        have hfH4 : Fits w (d.data.regs regHp + 1 + 1 + 1 + 1) := fits_mono (by omega) hF
        simp only [regHp, regX] at hfX1 hfH1 hfH2 hfH3 hfH4
        simp [assocSumInlInrArm, SafeAll, Safe, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ,
          rONE, h1, hfX1, hfH1, hfH2, hfH3, hfH4])
      (fun _ _ _ _ => rfl) le_rfl
    have hI2 := det_ite_false (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 1 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        0 < d.data.regs regX ∧ d.data.regs regX + 2 ≤ d.data.regs regHp ∧
        Fits w (d.data.regs regHp + 4))
      hIbr hIj hIE0
      (fun d _ ⟨hT1, _, hZ0, _⟩ => by simp [condHolds, hT1, hZ0])
      (fun _ _ ⟨_, h1, hZ, hpos, hxH, hF⟩ => ⟨h1, hZ, hpos, hxH, hF⟩)
    have hI1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX] _ hIpre) (rfl : _ = 3)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl (.inr vb))
          (d.data.regs regX) ∧ Fits w (d.data.regs regHp + 4))
      (Q' := fun d d' => d' = execs [.bin .add rD regX rONE, .load regX rD, .load rT regX] d)
      (t' := 3)
      (fun d ⟨h1, _, hR, hF⟩ => by
        have hxH := hR.2.2.1
        have hf1 : Fits w (d.data.regs regX + 1) := fits_mono (by omega) hF
        simp only [regX] at hf1
        simp [SafeAll, Safe, RAMBinOp.eval, regX, rONE, h1, hf1])
      (fun _ _ _ _ => rfl) le_rfl
    have hInl := det_seq hI1 hI2 (fun d _ ⟨h1, hZ, hR, hF⟩ rfl => by
      have hsub := hR.2.2.2.2
      have htag1 : d.data.mem (d.data.mem (d.data.regs regX + 1)) = 1 := hsub.2.2.2.1
      have hpos1 : 0 < d.data.mem (d.data.regs regX + 1) := hsub.1
      simp only [regX] at htag1 hpos1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, rT, h1, htag1]
      · simp [exec, RAMData.set, regX, rD, rONE, rT, h1]
      · simp [exec, RAMData.set, regX, rD, rZ, rT, hZ]
      · simp [exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, rT, h1, hpos1]
      · simpa [exec, RAMData.set, RAMBinOp.eval, regHp, regX, rD, rONE, rT, h1] using hsub.2.2.1
      · simpa [exec, RAMData.set, regHp, regX, rD, rT] using hF)
    have hInl' := DetB.len_eq
      (len' := (assocSumInlArm
        (o + [RAMInstr.const rONE 1, .const rZ 0, .load rT regX].length +
          assocSumInrArm.length + 2)).length)
      hInl (by simp [assocSumInlArm, iteC]; omega)
    have hOuter := det_ite_true (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        Repr w enc hb (d.data.regs regHp) d.data.mem (.sum (.sum A B) C) (.inl (.inr vb))
          (d.data.regs regX) ∧ Fits w (d.data.regs regHp + 4))
      hbr hj hInl'
      (fun d _ ⟨hT0, _, hZ0, _⟩ => by simp [condHolds, hT0, hZ0])
      (fun _ _ ⟨_, h1, hZ, hR, hF⟩ => ⟨h1, hZ, hR, hF⟩)
    have hFull := DetB.len_eq (len' := 26) (det_seq hP hOuter (fun c _ ⟨hR, _, _, hF⟩ rfl => by
        have htag0 : c.data.mem (c.data.regs regX) = 0 := hR.2.2.2.1
        simp only [regX] at htag0
        refine ⟨by simp [exec, RAMData.set, regX, rONE, rZ, rT, htag0],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          by simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR,
          by simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hF⟩))
      (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])
    refine ⟨_, det_of ⟨(hFull.mono' (Q' := fun _ _ => True) (t' := 26)
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)).run,
      fun c ⟨hpc, hpre0⟩ c' hc' => ?_⟩⟩
    have hq := DetB.queries hFull hNQ hpc hpre0
    obtain ⟨⟨hpc', rfl, _⟩, _⟩ := hFull.post c ⟨hpc, hpre0⟩ c' hc'
    obtain ⟨hR0, _, hhb, _⟩ := hpre0
    set hp := c.data.regs regHp
    set y := c.data.mem (c.data.regs regX + 1)
    have hy : 0 < y ∧ hb ≤ y ∧ y + 2 ≤ hp ∧ c.data.mem y = 1 ∧
        Repr w enc hb hp c.data.mem B vb (c.data.mem (y + 1)) := hR0.2.2.2.2
    set m1 := Function.update c.data.mem hp 0
    set m2 := Function.update m1 (hp + 1) (c.data.mem (y + 1))
    set m3 := Function.update m2 (hp + 2) 1
    set m4 := Function.update m3 (hp + 3) hp
    have hy2 : y + 2 ≤ hp := hy.2.2.1
    have hy1 : m1 (y + 1) = c.data.mem (y + 1) := by
      simp only [m1]
      rw [Function.update_of_ne (by dsimp only [hp, y] at hy2 ⊢; omega)]
    have hdat : ∀ pc₁ pc₂ pc₃ : Nat, (goto (execs assocSumInlInrArm
        (goto (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX]
          (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c) pc₁)) pc₂)) pc₃).data.mem =
        m4 := fun _ _ _ => by
      simp [assocSumInlInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ, rONE, hp, y,
        m1, m2, m3, m4, Nat.add_assoc]
    have hHp4 : ∀ pc₁ pc₂ pc₃ : Nat, (goto (execs assocSumInlInrArm
        (goto (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX]
          (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c) pc₁)) pc₂)) pc₃).data.regs
        regHp = hp + 4 := fun _ _ _ => by
      simp [assocSumInlInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ, rONE, hp,
        Nat.add_assoc]
    have hX2 : ∀ pc₁ pc₂ pc₃ : Nat, (goto (execs assocSumInlInrArm
        (goto (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX]
          (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c) pc₁)) pc₂)) pc₃).data.regs
        regX = hp + 2 := fun _ _ _ => by
      simp [assocSumInlInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rN, rT, rZ, rONE, hp,
        Nat.add_assoc]
    have hbelow : ∀ a, a < hp → m4 a = c.data.mem a := by
      intro a ha
      simp only [m4, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hag : AgreeOn hb hp c.data.mem m4 := fun a _ ha => hbelow a ha
    have hRB : Repr w enc hb (hp + 4) m4 B vb (c.data.mem (y + 1)) :=
      Repr_mono w enc m4 (by omega) B vb _ (Repr_stable w enc hag B vb _ hy.2.2.2.2)
    refine ⟨⟨hpc', ?_, ?_, ?_, ?_, hq, rfl, rfl⟩, by omega⟩
    · rw [hdat, hHp4, hX2]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · simp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_self]
      · have hm4_3 : m4 (hp + 2 + 1) = hp := by simp [m4]
        rw [hm4_3]
        refine ⟨by omega, hhb, by omega, ?_, ?_⟩
        · simp only [m4, m3, m2, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        · have hm4_1 : m4 (hp + 1) = c.data.mem (y + 1) := by
            simp only [m4, m3, m2]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          rw [hm4_1]
          exact hRB
    · rw [hHp4]; omega
    · rw [hHp4]
    · intro a ha; rw [hdat]; exact hbelow a ha
  · have hE0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      assocSumInrArm _ hE) (rfl : _ = 5)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧ Fits w (d.data.regs regHp + 4))
      (Q' := fun d d' => d' = execs assocSumInrArm d) (t' := 5)
      (fun d ⟨h1, hF⟩ => by
        have hf1 : Fits w (d.data.regs regHp + 1) := fits_mono (by omega) hF
        have hf2 : Fits w (d.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
        simp only [regHp] at hf1 hf2
        simp [assocSumInrArm, SafeAll, Safe, exec, RAMBinOp.eval, regHp, regX, rD, rONE, h1, hf1,
          hf2])
      (fun _ _ _ _ => rfl) le_rfl
    have hOuter := det_ite_false (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 1 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        Fits w (d.data.regs regHp + 4))
      hbr hj hE0
      (fun d _ ⟨hT1, _, hZ0, _⟩ => by simp [condHolds, hT1, hZ0])
      (fun _ _ ⟨_, h1, _, hF⟩ => ⟨h1, hF⟩)
    have hFull := DetB.len_eq (len' := 26) (det_seq hP hOuter (fun c _ ⟨hR, _, _, hF⟩ rfl => by
        have htag1 : c.data.mem (c.data.regs regX) = 1 := hR.2.2.2.1
        simp only [regX] at htag1
        refine ⟨by simp [exec, RAMData.set, regX, rONE, rZ, rT, htag1],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          by simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hF⟩))
      (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])
    refine ⟨_, det_of ⟨(hFull.mono' (Q' := fun _ _ => True) (t' := 26)
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)).run,
      fun c ⟨hpc, hpre0⟩ c' hc' => ?_⟩⟩
    have hq := DetB.queries hFull hNQ hpc hpre0
    obtain ⟨⟨hpc', rfl, _⟩, _⟩ := hFull.post c ⟨hpc, hpre0⟩ c' hc'
    obtain ⟨hR0, _, hhb, _⟩ := hpre0
    set hp := c.data.regs regHp
    set x := c.data.regs regX
    set m1 := Function.update c.data.mem hp 1
    set m2 := Function.update m1 (hp + 1) x
    have hdat : ∀ pc₁ pc₂ : Nat, (goto (execs assocSumInrArm
        (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c) pc₁)) pc₂).data.mem = m2 :=
      fun _ _ => by
      simp [assocSumInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rONE, rZ, rT, hp, x, m1, m2]
    have hHp2 : ∀ pc₁ pc₂ : Nat, (goto (execs assocSumInrArm
        (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c) pc₁)) pc₂).data.regs regHp =
        hp + 2 := fun _ _ => by
      simp [assocSumInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rONE, rZ, rT, hp, Nat.add_assoc]
    have hX0 : ∀ pc₁ pc₂ : Nat, (goto (execs assocSumInrArm
        (goto (execs [.const rONE 1, .const rZ 0, .load rT regX] c) pc₁)) pc₂).data.regs regX =
        hp := fun _ _ => by
      simp [assocSumInrArm, exec, RAMBinOp.eval, regHp, regX, rD, rONE, rZ, rT, hp]
    have hbelow : ∀ a, a < hp → m2 a = c.data.mem a := by
      intro a ha
      simp only [m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hag : AgreeOn hb hp c.data.mem m2 := fun a _ ha => hbelow a ha
    have hRC : Repr w enc hb (hp + 2) m2 (.sum B C) (.inr vc) x :=
      Repr_mono w enc m2 (by omega) (.sum B C) (.inr vc) x
        (Repr_stable w enc hag (.sum B C) (.inr vc) x
          ⟨hR0.1, hR0.2.1, hR0.2.2.1, hR0.2.2.2.1, hR0.2.2.2.2⟩)
    refine ⟨⟨hpc', ?_, ?_, ?_, ?_, hq, rfl, rfl⟩, by omega⟩
    · rw [hdat, hHp2, hX0]
      refine ⟨by omega, hhb, by omega, ?_, ?_⟩
      · simp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_self]
      · simp only [m2]; rw [Function.update_self]; exact hRC
    · rw [hHp2]; omega
    · rw [hHp2]; omega
    · intro a ha; rw [hdat]; exact hbelow a ha

/-- Append `assocSumCode` to any `DesFOK` block on `(.sum (.sum A B) C)` to obtain `DesFOK` on
`(.sum A (.sum B C))`. -/
theorem desFOK_assocSum {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum (.sum A B) C) tD In)
    (hc : BlockAt p (o + len) (assocSumCode (o + len)))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o (len + 26) hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  intro bs v' hv'
  obtain ⟨v, hv, rfl⟩ := hIn bs v' hv'
  obtain ⟨g1, hg1⟩ := hD bs v hv
  obtain ⟨g2, hg2⟩ := assocSum_det (spec := spec) hw (M := M) (enc := enc) (o + len) hb A B C v hc
  have hg2' : BlockSpec (spec := spec) w M p (o + len) 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      (DesFPost w enc hb regX (fun i => i = regFp ∨ i = regSt) 26 (.sum A (.sum B C))
        (assocSumVal v))
      26 (fun c => pure (some (g2 c))) :=
    hg2.mono (fun _ h => h) (fun _ _ _ ⟨hpc, _, hR, h1, h2, hb0, hq, hfp, hst⟩ =>
      ⟨hpc, hR, h1, by omega, hb0, hq, by rintro i (rfl | rfl) <;> assumption⟩) le_rfl
  have hg1' : BlockSpec (spec := spec) w M p o len
      (DesFPre w hb regC regT (tD bs.length + 26) bs)
      (DesFPost w enc hb regX (fun i => i = regFp ∨ i = regSt) (tD bs.length)
        (.sum (.sum A B) C) v)
      (tD bs.length) (fun c => pure (some (g1 c))) :=
    hg1.mono (fun _ ⟨hpc, hT, hW, hpk, h0b, hhb, hF⟩ =>
      ⟨hpc, hT, hW, hpk, h0b, hhb, fits_mono (by omega) hF⟩) (fun _ _ _ hq => hq) le_rfl
  refine ⟨_, block_mono (det_seq_block hg1' hg2' ?_) ?_ ?_ le_rfl⟩
  · rintro c - ⟨-, -, -, h0b, hhb, hF⟩ - ⟨hR, hle, hle', -, -, -⟩
    exact ⟨hR, h0b, by omega, fits_mono (by omega) hF⟩
  · rintro _ _ h
    exact h
  · rintro c c₂ - - - ⟨⟨_, hle1, hle1', hb1, hq1, hK1⟩, rfl, ⟨hR2, hle2, hle2', hb2, hq2, hK2⟩⟩
    refine ⟨hR2, by omega, by dsimp only; omega, fun a ha => ?_, hq2.trans hq1,
      fun i hi => (hK2 i hi).trans (hK1 i hi)⟩
    rw [hb2 a (by omega), hb1 a ha]

private theorem desFOK_assocSum' {S : Sig} {ι : Type} {spec : OracleSpec ι}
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

/-- Left-associated 5-way sum `((((Q0 ⊕ Q1) ⊕ Q2) ⊕ Q3) ⊕ Q4)` matching `SM.spec`. -/
@[expose, reducible] def sumL5 {S : Sig} (Q0 Q1 Q2 Q3 Q4 : Ty S) : Ty S :=
  .sum (.sum (.sum (.sum Q0 Q1) Q2) Q3) Q4

/-- Right-associated 5-way sum `Q0 ⊕ (Q1 ⊕ (Q2 ⊕ (Q3 ⊕ Q4)))` matching `(fig8SmCodec ℓ Pt).Q`. -/
@[expose, reducible] def sumR5 {S : Sig} (Q0 Q1 Q2 Q3 Q4 : Ty S) : Ty S :=
  .sum Q0 (.sum Q1 (.sum Q2 (.sum Q3 Q4)))

/-- Value conversion from 5-way left-associated sum to 5-way right-associated sum. -/
@[expose] def assoc5Val {α0 α1 α2 α3 α4 : Type} :
    ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) → α0 ⊕ (α1 ⊕ (α2 ⊕ (α3 ⊕ α4)))
  | .inl (.inl (.inl (.inl q0))) => .inl q0
  | .inl (.inl (.inl (.inr q1))) => .inr (.inl q1)
  | .inl (.inl (.inr q2)) => .inr (.inr (.inl q2))
  | .inl (.inr q3) => .inr (.inr (.inr (.inl q3)))
  | .inr q4 => .inr (.inr (.inr (.inr q4)))

private theorem assoc5Val_eq {α0 α1 α2 α3 α4 : Type}
    (x : ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4)) :
    assocSumVal (assocSumVal (assocSumVal x)) = assoc5Val x := by
  rcases x with (((q0 | q1) | q2) | q3) | q4 <;> rfl

/-- Three consecutive root applications of `assocSumCode` (`78` instructions). -/
@[expose] def assoc5Code (o : Nat) : List (RAMInstr numRegs) :=
  assocSumCode o ++ (assocSumCode (o + 26) ++ assocSumCode (o + 52))

theorem assoc5Code_length (o : Nat) : (assoc5Code o).length = 78 := by
  simp [assoc5Code, assocSumCode_length]

/-- Phase deserializer block for 5-way right-associated `Fig8G` queries (`fig8SmCodec.Q`). -/
@[expose] def phaseDesAssoc5Code {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 : Ty (atomicSig ℓ Pt))
    (hL : (sumL5 Q0 Q1 Q2 Q3 Q4).NoTbl) (o : Nat) : List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++
    (sLayPtDesCode w hw (sumL5 Q0 Q1 Q2 Q3 Q4) hL (o + 4) ++
      assoc5Code (o + 4 + sLayPtDesLen w hw (sumL5 Q0 Q1 Q2 Q3 Q4) hL)))

@[expose] def phaseDesAssoc5Len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 : Ty (atomicSig ℓ Pt))
    (hL : (sumL5 Q0 Q1 Q2 Q3 Q4).NoTbl) : Nat :=
  4 + sLayPtDesLen w hw (sumL5 Q0 Q1 Q2 Q3 Q4) hL + 78

theorem phaseDesAssoc5Code_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 : Ty (atomicSig ℓ Pt))
    (hL : (sumL5 Q0 Q1 Q2 Q3 Q4).NoTbl) (o : Nat) :
    (phaseDesAssoc5Code w hw Q0 Q1 Q2 Q3 Q4 hL o).length =
      phaseDesAssoc5Len w hw Q0 Q1 Q2 Q3 Q4 hL := by
  simp [phaseDesAssoc5Code, phaseDesAssoc5Len, desPrologue, sLayPtDesCode_length,
    assoc5Code_length]; omega


/-- Left-associated 6-way sum `(((((Q0 ⊕ Q1) ⊕ Q2) ⊕ Q3) ⊕ Q4) ⊕ Q5)` matching `SM.specDF`. -/
@[expose, reducible] def sumL6 {S : Sig} (Q0 Q1 Q2 Q3 Q4 Q5 : Ty S) : Ty S :=
  .sum (.sum (.sum (.sum (.sum Q0 Q1) Q2) Q3) Q4) Q5

/-- Right-associated 6-way sum `Q0 ⊕ (Q1 ⊕ (Q2 ⊕ (Q3 ⊕ (Q4 ⊕ Q5))))` matching `(fig8SmCodecDF ℓ Pt).Q`. -/
@[expose, reducible] def sumR6 {S : Sig} (Q0 Q1 Q2 Q3 Q4 Q5 : Ty S) : Ty S :=
  .sum Q0 (.sum Q1 (.sum Q2 (.sum Q3 (.sum Q4 Q5))))

/-- Value conversion from 6-way left-associated sum to 6-way right-associated sum. -/
@[expose] def assoc6Val {α0 α1 α2 α3 α4 α5 : Type} :
    (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5) → α0 ⊕ (α1 ⊕ (α2 ⊕ (α3 ⊕ (α4 ⊕ α5))))
  | .inl (.inl (.inl (.inl (.inl q0)))) => .inl q0
  | .inl (.inl (.inl (.inl (.inr q1)))) => .inr (.inl q1)
  | .inl (.inl (.inl (.inr q2))) => .inr (.inr (.inl q2))
  | .inl (.inl (.inr q3)) => .inr (.inr (.inr (.inl q3)))
  | .inl (.inr q4) => .inr (.inr (.inr (.inr (.inl q4))))
  | .inr q5 => .inr (.inr (.inr (.inr (.inr q5))))

private theorem assoc6Val_eq {α0 α1 α2 α3 α4 α5 : Type}
    (x : (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5)) :
    assocSumVal (assocSumVal (assocSumVal (assocSumVal x))) = assoc6Val x := by
  rcases x with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rfl

/-- Four consecutive root applications of `assocSumCode` (`104` instructions). -/
@[expose] def assoc6Code (o : Nat) : List (RAMInstr numRegs) :=
  assocSumCode o ++ (assocSumCode (o + 26) ++ (assocSumCode (o + 52) ++ assocSumCode (o + 78)))

theorem assoc6Code_length (o : Nat) : (assoc6Code o).length = 104 := by
  simp [assoc6Code, assocSumCode_length]

/-- Phase deserializer block for 6-way right-associated `Fig8DFG` queries (`fig8SmCodecDF.Q`). -/
@[expose] def phaseDesAssoc6Code {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (hL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) (o : Nat) : List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++
    (sLayPtDesCode w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) hL (o + 4) ++
      assoc6Code (o + 4 + sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) hL)))

@[expose] def phaseDesAssoc6Len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (hL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) : Nat :=
  4 + sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) hL + 104

theorem phaseDesAssoc6Code_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (hL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) (o : Nat) :
    (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 hL o).length =
      phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 hL := by
  simp [phaseDesAssoc6Code, phaseDesAssoc6Len, desPrologue, sLayPtDesCode_length,
    assoc6Code_length]; omega

/-- Closed `Phase.DesOK` for `phaseDesAssoc6Code`. -/
theorem phaseDesAssoc6Code_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      4 + ndesTD (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) w bs.length + 104 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha)) hb T
      (sumR6 Q0 Q1 Q2 Q3 Q4 Q5) In := by
  let lD := sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest1
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  have hF0 := desFOK_of_desFOKN_zero (spec := spec) hw h0
    (sLayPt_desFOKN_fpSt (spec := spec) hw hPt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) ha M p (o + 4) hb hdes)
  let In0 : List Bool → (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop :=
    fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOK_assocSum' (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1 (fun _ _ h => h)
  have hF2 := desFOK_assocSum' (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2 (fun _ _ h => h)
  have hF3 := desFOK_assocSum' (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3 (fun _ _ h => h)
  have hF4 := desFOK_assocSum' (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by omega) (by omega) hF3 ha4
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (assocSumVal vL)),
        ⟨assocSumVal (assocSumVal vL), ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [assoc6Val_eq, hEq])
  have hOut := DesFOK.toDesOK (spec := spec) (T := T - 3) hpro hF4 (Or.inr rfl)
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      omega)
  simpa only [phaseDesAssoc6Len, show 3 + (1 + lD + 104) = 4 + lD + 104 by omega,
    show 3 + (T - 3) = T by omega] using hOut

/-- Left-associated 5-way query type for `Fig8G Pt ℓ` (`(fig8SmCodec ℓ Pt).Q` before reassociation). -/
@[expose, reducible] def fig8SmQL (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  sumL5
    (.prod .bool (.prod (.prod lpubT PlainT) (.opt BV256)))
    (.prod .bool (.prod (.prod lpubT PlainT) (.prod (.prod lpubT PlainT) (.opt BV256))))
    (.prod .bool fig8CtT)
    (.prod .bool fig8CtT)
    .bool

/-- Left-associated 6-way query type for `Fig8DFG Pt ℓ` (`(fig8SmCodecDF ℓ Pt).Q` before reassociation). -/
@[expose, reducible] def fig8SmDFQL (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  sumL6
    (.prod .bool (.prod (.prod lpubT PlainT) (.opt BV256)))
    (.prod .bool (.prod (.prod lpubT PlainT) (.prod (.prod lpubT PlainT) (.opt BV256))))
    (.prod .bool fig8CtT)
    (.prod .bool fig8CtT)
    .bool
    (.prod .bool (.prod fig8CtT fig8CtT))

theorem fig8SmQL_adm {ℓ : ℕ} {Pt : Type} : adm ℓ Pt (fig8SmQL ℓ Pt) = true := rfl

theorem fig8SmDFQL_adm {ℓ : ℕ} {Pt : Type} : adm ℓ Pt (fig8SmDFQL ℓ Pt) = true := rfl

/-- Map a `Fig8G Pt ℓ` query directly to `fig8SmQL ℓ Pt` (`assoc5Val ∘ fig8SmQLOfQ = fig8SmCodec.qenc`). -/
@[expose] def fig8SmQLOfQ {ℓ : ℕ} {Pt : Type} :
    (Fig8G Pt ℓ).Domain → (fig8SmQL ℓ Pt).denote
  | .inl (.inl (.inl (.inl (p, (pub, m), r)))) =>
      .inl (.inl (.inl (.inl (partyToBool p, ((lpubV pub, m), r)))))
  | .inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), r)))) =>
      .inl (.inl (.inl (.inr (partyToBool p, ((lpubV pub0, m0), ((lpubV pub1, m1), r))))))
  | .inl (.inl (.inr (p, c))) =>
      .inl (.inl (.inr (partyToBool p, fig8CtV c)))
  | .inl (.inr (p, c)) =>
      .inl (.inr (partyToBool p, fig8CtV c))
  | .inr p =>
      .inr (partyToBool p)

/-- Map a `Fig8DFG Pt ℓ` query directly to `fig8SmDFQL ℓ Pt` (`assoc6Val ∘ fig8SmDFQLOfQ = fig8SmCodecDF.qenc`). -/
@[expose] def fig8SmDFQLOfQ {ℓ : ℕ} {Pt : Type} :
    (Fig8DFG Pt ℓ).Domain → (fig8SmDFQL ℓ Pt).denote
  | .inl (.inl (.inl (.inl (.inl (p, (pub, m), r))))) =>
      .inl (.inl (.inl (.inl (.inl (partyToBool p, ((lpubV pub, m), r))))))
  | .inl (.inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), r))))) =>
      .inl (.inl (.inl (.inl (.inr (partyToBool p, ((lpubV pub0, m0), ((lpubV pub1, m1), r)))))))
  | .inl (.inl (.inl (.inr (p, c)))) =>
      .inl (.inl (.inl (.inr (partyToBool p, fig8CtV c))))
  | .inl (.inl (.inr (p, c))) =>
      .inl (.inl (.inr (partyToBool p, fig8CtV c)))
  | .inl (.inr p) =>
      .inl (.inr (partyToBool p))
  | .inr (p, c1, c2) =>
      .inr (partyToBool p, (fig8CtV c1, fig8CtV c2))

theorem assoc5Val_fig8SmQLOfQ {ℓ : ℕ} {Pt : Type} (t : (Fig8G Pt ℓ).Domain) :
    assoc5Val (fig8SmQLOfQ t) = (fig8SmCodec ℓ Pt).qenc t := by
  rcases t with ((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> rfl

theorem assoc6Val_fig8SmDFQLOfQ {ℓ : ℕ} {Pt : Type} (t : (Fig8DFG Pt ℓ).Domain) :
    assoc6Val (fig8SmDFQLOfQ t) = (fig8SmCodecDF ℓ Pt).qenc t := by
  rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) |
      ⟨p, c1, c2⟩) <;> rfl

theorem natLeavesFit_fig8SmQLOfQ {ℓ w : ℕ} {Pt : Type} (t : (Fig8G Pt ℓ).Domain) :
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w (fig8SmQL ℓ Pt)
        (fig8SmQLOfQ t) := by
  rcases t with ((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;>
    exact id

theorem natLeavesFit_fig8SmDFQLOfQ {ℓ w : ℕ} {Pt : Type} (t : (Fig8DFG Pt ℓ).Domain) :
    natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w (fig8SmDFQL ℓ Pt)
        (fig8SmDFQLOfQ t) := by
  rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) |
      ⟨p, c1, c2⟩) <;>
    exact id

private theorem encode_partyToBool (p : Party) :
    BitCodec.encode (partyToBool p) = BitCodec.encode p := by
  cases p <;> rfl

private theorem fig8CtOfV_fig8CtV {ℓ : ℕ} {Pt : Type}
    (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) :
    fig8CtOfV (ℓ := ℓ) (Pt := Pt) (fig8CtV c) = c := by
  rcases c with ⟨hdr, lc⟩
  simp [fig8CtV, fig8CtOfV, lctOfV_lctV]

theorem fig8SmQL_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (t : (Fig8G Pt ℓ).Domain) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm))
        (fig8SmQLOfQ t) =
      BitCodec.encode t := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have hp : ∀ p, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := by
    rintro ⟨pn, pq, s, addrs⟩
    simp [lpubV, lpubOfV]
  rcases t with ((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p)
  · change [false, false, false, false] ++
        (BitCodec.encode (partyToBool p) ++
          ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (lpubV pub) ++ BitCodec.encode m) ++
            BitCodec.encode r)) =
      [false, false, false, false] ++
        (BitCodec.encode p ++ ((BitCodec.encode pub ++ BitCodec.encode m) ++ BitCodec.encode r))
    rw [encode_partyToBool p, bitCodec_lpub _ (lpubV pub), hp pub]
  · change [false, false, false, true] ++
        (BitCodec.encode (partyToBool p) ++
          ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (lpubV pub0) ++ BitCodec.encode m0) ++
            ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (lpubV pub1) ++ BitCodec.encode m1) ++
              BitCodec.encode r))) =
      [false, false, false, true] ++
        (BitCodec.encode p ++
          ((BitCodec.encode pub0 ++ BitCodec.encode m0) ++
            ((BitCodec.encode pub1 ++ BitCodec.encode m1) ++ BitCodec.encode r)))
    rw [encode_partyToBool p, bitCodec_lpub _ (lpubV pub0), bitCodec_lpub _ (lpubV pub1),
      hp pub0, hp pub1]
  · change [false, false, true] ++
        (BitCodec.encode (partyToBool p) ++
          ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (fig8CtV c)) =
      [false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)
    rw [encode_partyToBool p, bitCodec_fig8Ct _ (fig8CtV c), fig8CtOfV_fig8CtV]
  · change [false, true] ++
        (BitCodec.encode (partyToBool p) ++
          ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (fig8CtV c)) =
      [false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)
    rw [encode_partyToBool p, bitCodec_fig8Ct _ (fig8CtV c), fig8CtOfV_fig8CtV]
  · change [true] ++ BitCodec.encode (partyToBool p) = [true] ++ BitCodec.encode p
    rw [encode_partyToBool p]

theorem fig8SmDFQL_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8DFG Pt ℓ).Domain) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm))
        (fig8SmDFQLOfQ t) =
      BitCodec.encode t := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have hp : ∀ p, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := by
    rintro ⟨pn, pq, s, addrs⟩
    simp [lpubV, lpubOfV]
  rcases t with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) |
      ⟨p, c1, c2⟩)
  · change [false, false, false, false, false] ++
        (BitCodec.encode (partyToBool p) ++
          ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (lpubV pub) ++ BitCodec.encode m) ++
            BitCodec.encode r)) =
      [false, false, false, false, false] ++
        (BitCodec.encode p ++ ((BitCodec.encode pub ++ BitCodec.encode m) ++ BitCodec.encode r))
    rw [encode_partyToBool p, bitCodec_lpub _ (lpubV pub), hp pub]
  · change [false, false, false, false, true] ++
        (BitCodec.encode (partyToBool p) ++
          ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (lpubV pub0) ++ BitCodec.encode m0) ++
            ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (lpubV pub1) ++ BitCodec.encode m1) ++
              BitCodec.encode r))) =
      [false, false, false, false, true] ++
        (BitCodec.encode p ++
          ((BitCodec.encode pub0 ++ BitCodec.encode m0) ++
            ((BitCodec.encode pub1 ++ BitCodec.encode m1) ++ BitCodec.encode r)))
    rw [encode_partyToBool p, bitCodec_lpub _ (lpubV pub0), bitCodec_lpub _ (lpubV pub1),
      hp pub0, hp pub1]
  · change [false, false, false, true] ++
        (BitCodec.encode (partyToBool p) ++
          ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (fig8CtV c)) =
      [false, false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)
    rw [encode_partyToBool p, bitCodec_fig8Ct _ (fig8CtV c), fig8CtOfV_fig8CtV]
  · change [false, false, true] ++
        (BitCodec.encode (partyToBool p) ++
          ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (fig8CtV c)) =
      [false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)
    rw [encode_partyToBool p, bitCodec_fig8Ct _ (fig8CtV c), fig8CtOfV_fig8CtV]
  · change [false, true] ++ BitCodec.encode (partyToBool p) = [false, true] ++ BitCodec.encode p
    rw [encode_partyToBool p]
  · change [true] ++
        (BitCodec.encode (partyToBool p) ++
          (((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (fig8CtV c1) ++
            ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (fig8CtV c2))) =
      [true] ++ (BitCodec.encode p ++ (BitCodec.encode c1 ++ BitCodec.encode c2))
    rw [encode_partyToBool p, bitCodec_fig8Ct _ (fig8CtV c1), bitCodec_fig8Ct _ (fig8CtV c2),
      fig8CtOfV_fig8CtV, fig8CtOfV_fig8CtV]

/-- Concrete 5-arm phase deserializer for `(fig8SmCodec ℓ Pt).Q`. -/
@[expose] def fig8SmQDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (o : Nat) : List (RAMInstr numRegs) :=
  phaseDesAssoc5Code (ℓ := ℓ) (Pt := Pt) w hw
    (.prod .bool (.prod (.prod lpubT PlainT) (.opt BV256)))
    (.prod .bool (.prod (.prod lpubT PlainT) (.prod (.prod lpubT PlainT) (.opt BV256))))
    (.prod .bool fig8CtT)
    (.prod .bool fig8CtT)
    .bool
    (adm_noTbl _ fig8SmQL_adm) o

@[expose] def fig8SmQDesLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) : Nat :=
  phaseDesAssoc5Len (ℓ := ℓ) (Pt := Pt) w hw
    (.prod .bool (.prod (.prod lpubT PlainT) (.opt BV256)))
    (.prod .bool (.prod (.prod lpubT PlainT) (.prod (.prod lpubT PlainT) (.opt BV256))))
    (.prod .bool fig8CtT)
    (.prod .bool fig8CtT)
    .bool
    (adm_noTbl _ fig8SmQL_adm)

theorem fig8SmQDesCode_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (o : Nat) :
    (fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw o).length =
      fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw :=
  phaseDesAssoc5Code_length w hw _ _ _ _ _ _ o


/-- Concrete 6-arm phase deserializer for `(fig8SmCodecDF ℓ Pt).Q` (extending `fig8SmQDesCode` by
`.df` for `OuterDFSlice`). -/
@[expose] def fig8SmDFQDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (o : Nat) : List (RAMInstr numRegs) :=
  phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw
    (.prod .bool (.prod (.prod lpubT PlainT) (.opt BV256)))
    (.prod .bool (.prod (.prod lpubT PlainT) (.prod (.prod lpubT PlainT) (.opt BV256))))
    (.prod .bool fig8CtT)
    (.prod .bool fig8CtT)
    .bool
    (.prod .bool (.prod fig8CtT fig8CtT))
    (adm_noTbl _ fig8SmDFQL_adm) o

@[expose] def fig8SmDFQDesLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) : Nat :=
  phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw
    (.prod .bool (.prod (.prod lpubT PlainT) (.opt BV256)))
    (.prod .bool (.prod (.prod lpubT PlainT) (.prod (.prod lpubT PlainT) (.opt BV256))))
    (.prod .bool fig8CtT)
    (.prod .bool fig8CtT)
    .bool
    (.prod .bool (.prod fig8CtT fig8CtT))
    (adm_noTbl _ fig8SmDFQL_adm)

theorem fig8SmDFQDesCode_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (o : Nat) :
    (fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw o).length =
      fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw :=
  phaseDesAssoc6Code_length w hw _ _ _ _ _ _ _ o


end PhaseDes


/-! ## 2. Shared Untagged `(fig8SmCodec ℓ Pt).R` (`= (fig8SmCodecDF ℓ Pt).R`) Native Serializer -/

section TailSer


/-- Tail-position stream writer postcondition (`rR` may also be modified). -/
@[expose] def TWrPost (w : Nat) (lenR : Fin numRegs) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
      c'.data.regs i = c.data.regs i

private theorem tWrPost_of_wrPost {w : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (h : WrPost w lenR acc new c c') :
    TWrPost w lenR acc new c c' :=
  ⟨h.1, h.2.1, fun i h1 h2 h3 h4 h5 h6 _ h8 => h.2.2 i h1 h2 h3 h4 h5 h6 h8⟩

private theorem tWrPost_data {w : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c d c' d' : RAMCfg numRegs} (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : TWrPost w lenR acc new d d') : TWrPost w lenR acc new c c' := by
  simp only [TWrPost, hc, hc']
  exact h

private theorem tWrPost_after_nav {w : Nat} {lenR : Fin numRegs} {π acc new : List Bool}
    {c c' : RAMCfg numRegs} (h1 : c.data.regs rONE = 1)
    (hp : TWrPost w lenR acc new (execs (navCode π) c) c') :
    TWrPost w lenR acc new c c' := by
  have hd := navCode_data π c h1
  obtain ⟨hl, hm, hr⟩ := hp
  refine ⟨hl, by simpa [hd] using hm, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
  rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]
  simp [hd, i1]

private theorem tWrPost_trans {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {acc bs₁ bs₂ : List Bool} {c c₁ c₂ : RAMCfg numRegs} (hw : 0 < w)
    (hp₁ : TWrPost w lenR acc bs₁ c c₁) (hp₂ : TWrPost w lenR (acc ++ bs₁) bs₂ c₁ c₂) :
    TWrPost w lenR acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, hmem₁, hregs₁⟩ := hp₁
  obtain ⟨hlen₂, hmem₂, hregs₂⟩ := hp₂
  have hrC := hregs₁ rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (lenR_ne h13 (by decide)).symm
  refine ⟨by rw [hlen₂, List.append_assoc], ?_, fun i h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  · rw [hmem₂, hrC, hmem₁, List.append_assoc]
    exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp))
  · rw [hregs₂ i h1 h2 h3 h4 h5 h6 h7 h8, hregs₁ i h1 h2 h3 h4 h5 h6 h7 h8]

/-- Tail-position native bit-stream serializer (`rR` allowed to change on exit). -/
structure TSerI {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : t.denote → List Bool
  time : t.denote → Nat
  bits_le_time : ∀ v, (bits v).length ≤ time v
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (NSerPre w enc lenR hb H R t v π acc (bits v).length) g
      (TWrPost w lenR acc (bits v)) (time v)

/-- Every `NSerI` lifts to `TSerI`. -/
@[expose] def ofNSerI {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : NSerI w enc lenR t π) :
    TSerI w enc lenR t π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits := A.bits
  time := A.time
  bits_le_time := A.bits_le_time
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq => tWrPost_of_wrPost hq) le_rfl⟩

private theorem det_after_navTSer {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc new : List Bool} {m o L T : Nat} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (TWrPost w lenR acc new) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre w enc lenR hb H R t v π acc m)
      (fun c => g (execs (navCode π) c))
      (TWrPost w lenR acc new) ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCode_safe w H hc.fitsH π c hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ hq => hq) le_rfl
  exact (det_seq hA hrest (fun _ _ hc _ => nserPre_after_nav h13 hc)).mono'
    (fun _ h => h) (fun _ _ hc hq => tWrPost_after_nav hc.wrPre.one hq.2) le_rfl

/-- Product where `A : NSerI` (preserving `rR`) precedes `B : TSerI` (at tail position). -/
@[expose] def tserProd {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true])) :
    TSerI w enc lenR (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by
    have h1 := A.bits_le_time v.1
    have h2 := B.bits_le_time v.2
    simp only [List.length_append]; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨g1, h1⟩ := A.ok (spec := spec) M p o hb H R v.1 acc hb1
    have h1' := h1.mono'
      (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
      (fun _ hc' => by
        obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
        refine ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
          navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
        rw [navFrom_append]; simpa using hr1)
      (fun _ _ _ hq => hq) le_rfl
    obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
    have h12 := det_seq h1' h2 (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => tWrPost_trans h13 hc'.wrPre.wpos (tWrPost_of_wrPost hq1) hq2)
      le_rfl⟩

/-- `Option t` for `A : TSerI`. -/
@[expose] def tserOpt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [false])) : TSerI w enc lenR (.opt t) π where
  code o :=
    navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => wrConst lenR true o' ++ A.code (o' + 12))
      (fun o' => wrConst lenR false o')
  len := (navCode π).length + ((12 + A.len) + 2 + 12)
  code_length _ := by simp [iteC, wrConst_length, A.code_length]; omega
  qfree _ := (qfree_navCode π).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (A.qfree _))
    (fun _ => qfree_wrConst lenR false _))
  bits
    | none => [false]
    | some a => true :: A.bits a
  time
    | none => (navCode π).length + 18
    | some a => (navCode π).length + 18 + A.time a
  bits_le_time
    | none => by simp
    | some a => by have := A.bits_le_time a; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
      simp [wrConst_length, A.code_length]
    have hTLen : (wrConst lenR false
        (o + (navCode π).length + (wrConst lenR true (o + (navCode π).length + 1) ++
          A.code (o + (navCode π).length + 1 + 12)).length + 2)).length = 12 :=
      wrConst_length _ _ _
    cases v with
    | none =>
        obtain ⟨g0, h0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false
          acc _ h13 hT
        have h0' := DetB.len_eq h0 hTLen
        have hI := det_ite_true (.eq rX rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj h0'
          (fun c _ ⟨hc', hX⟩ => by
            have hrep : navFrom c.data.mem R π = 0 := hc'.repr
            simp [condHolds, hX, hrep, hc'.wrPre.zero])
          (fun c _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre)
        have hI' : DetB (spec := spec) w M p (o + (navCode π).length) ((12 + A.len) + 2 + 12)
            (fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost w lenR acc [false]) 18 :=
          DetB.len_eq (hI.mono' (Q' := TWrPost w lenR acc [false]) (t' := 18) (fun _ h => h)
            (fun c _ _ hq => tWrPost_of_wrPost (wrPost_data (goto_data c _).symm rfl hq))
            (by decide))
            (by simp [wrConst_length, A.code_length])
        exact ⟨_, det_after_navTSer h13 hnav hI'⟩
    | some a =>
        obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
        obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true
          acc _ h13 hE1
        have h1' := (DetB.len_eq h1 (wrConst_length _ _ _)).mono'
          (Pre' := NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
          (fun _ hc' => wrPre_mono hc'.wrPre (by omega)) (fun _ _ _ hq => hq) le_rfl
        obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
        have h12 := det_seq h1' h2 (fun c _ hc' hq1 => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.repr
          exact nserPre_after_post h13
            (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.wrPre)
            hc'.root hc'.hpLeC (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        have h12' := DetB.len_eq (h12.mono' (fun _ h => h)
          (fun _ _ hc' ⟨hq1, hq2⟩ => tWrPost_trans h13 hc'.wrPre.wpos (tWrPost_of_wrPost hq1) hq2)
          le_rfl) hELen.symm
        have hI := det_ite_false (.eq rX rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc
              (1 + (A.bits a).length) c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj h12'
          (fun c _ ⟨hc', hX⟩ => by
            have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
            simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
          (fun c _ ⟨hc', _⟩ => hc'.goto_pc _)
        have hI' : DetB (spec := spec) w M p (o + (navCode π).length) ((12 + A.len) + 2 + 12)
            (fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost w lenR acc (true :: A.bits a)) (18 + A.time a) :=
          DetB.len_eq (hI.mono' (Q' := TWrPost w lenR acc (true :: A.bits a))
            (t' := 18 + A.time a) (fun _ h => h)
            (fun c _ _ hq => tWrPost_data (goto_data c _).symm (goto_data _ _) hq)
            (by omega)) (by simp [wrConst_length, A.code_length])
        exact ⟨_, (det_after_navTSer h13 hnav hI').mono'
          (t' := (navCode π).length + 18 + A.time a)
          (fun _ h => h.mono (by simp; omega)) (fun _ _ _ hq => hq) (by omega)⟩

/-- **Untagged `.sum t u` (`TSerI`)**: branches on `mem[navFrom mem R π]` (`0 ↦ A.bits a`,
`1 ↦ B.bits b`) without emitting a sum-tag bit. -/
@[expose] def tserUntaggedSum {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [true])) (B : TSerI w enc lenR u (π ++ [true])) :
    TSerI w enc lenR (.sum t u) π where
  code o :=
    navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => B.code o')
      (fun o' => A.code o'))
  len := (navCode π).length + (1 + (B.len + 2 + A.len))
  code_length _ := by simp [iteC, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => B.qfree _) (fun _ => A.qfree _)))
  bits
    | .inl a => A.bits a
    | .inr b => B.bits b
  time
    | .inl a => (navCode π).length + 4 + A.time a
    | .inr b => (navCode π).length + 4 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; simp only; omega
    | .inr b => by have := B.bits_le_time b; simp only; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCode π).length)
        ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    rw [B.code_length, A.code_length] at hj
    rw [B.code_length] at hbr hT
    set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (t' := 1) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q)
      le_rfl
    have hLoadPre : ∀ c,
        NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
        c.data.regs rX = navFrom c.data.mem R π →
        NSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
        (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
      intro c hc' hX
      have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
      refine ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
        by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
        by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len],
        by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
        by simp [exec, hX]⟩
    cases v with
    | inl a =>
        obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p _ hb H R a acc hT
        have hI := det_ite_true (.eq rT rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          hbr hj hA0
          (fun c _ ⟨hc', hT0⟩ => by
            have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1
            simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun c _ ⟨hc', _⟩ => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
            refine ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
              navIn_append _ _ _ _ true hc'.navIn (by simp; omega), ?_⟩
            rw [navFrom_append]; simpa using hr)
        have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        have hLI' : DetB (spec := spec) w M p (o + (navCode π).length)
            (1 + (B.len + 2 + A.len))
            (fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost w lenR acc (A.bits a)) (4 + A.time a) :=
          hLI.mono' (Q' := TWrPost w lenR acc (A.bits a)) (t' := 4 + A.time a)
            (fun _ h => h) (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := tWrPost_data (goto_data _ _).symm rfl hq.2
              refine ⟨hl, by simpa [exec] using hm, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
              rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [exec, i2]) (by omega)
        exact ⟨_, (det_after_navTSer h13 hnav hLI').mono'
          (t' := (navCode π).length + 4 + A.time a)
          (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩
    | inr b =>
        obtain ⟨gB, hB0⟩ := B.ok (spec := spec) M p _ hb H R b acc hE
        have hI := det_ite_false (.eq rT rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          hbr hj hB0
          (fun c _ ⟨hc', hT0⟩ => by
            have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1
            simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun c _ ⟨hc', _⟩ => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
            refine ⟨wrPre_goto _ hc'.wrPre, hc'.root, hc'.hpLeC,
              navIn_append _ _ _ _ true hc'.navIn (by simp; omega), ?_⟩
            rw [navFrom_append]; simpa using hr)
        have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        have hLI' : DetB (spec := spec) w M p (o + (navCode π).length)
            (1 + (B.len + 2 + A.len))
            (fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost w lenR acc (B.bits b)) (4 + B.time b) :=
          hLI.mono' (Q' := TWrPost w lenR acc (B.bits b)) (t' := 4 + B.time b)
            (fun _ h => h) (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := tWrPost_data (goto_data _ _).symm (goto_data _ _) hq.2
              refine ⟨hl, by simpa [exec] using hm, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
              rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [exec, i2]) (by omega)
        exact ⟨_, (det_after_navTSer h13 hnav hLI').mono'
          (t' := (navCode π).length + 4 + B.time b)
          (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- Canonical `BitCodec` list encoding `l.foldr (fun x acc => true :: (f x ++ acc)) [false]`. -/
@[expose] def encodeListBits {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (f a ++ encodeListBits f l)

@[expose] def listTimeSum {α : Type} (ft : α → Nat) : List α → Nat
  | [] => 16
  | a :: l => (16 + ft a + 3 + 2) + listTimeSum ft l

private theorem encodeListBits_le_time {α : Type} {f : α → List Bool} {ft : α → Nat}
    (h : ∀ a, (f a).length ≤ ft a) :
    ∀ l : List α, (encodeListBits f l).length ≤ listTimeSum ft l
  | [] => by simp [encodeListBits, listTimeSum]
  | a :: l => by
      have ha := h a
      have ih := encodeListBits_le_time h l
      simp only [encodeListBits, listTimeSum, List.length_cons, List.length_append]
      omega

private theorem listTimeSum_le_linear {α : Type} {f : α → List Bool} {ft : α → Nat} {K C : Nat}
    (h : ∀ a, ft a ≤ K * (f a).length + C) :
    ∀ l : List α, listTimeSum ft l ≤ max K (21 + C) * (encodeListBits f l).length
  | [] => by
      have hm : 21 + C ≤ max K (21 + C) := Nat.le_max_right K (21 + C)
      simp only [listTimeSum, encodeListBits, List.length_singleton, Nat.mul_one]
      omega
  | a :: l => by
      have ha := h a
      have ih := listTimeSum_le_linear h l
      set M := max K (21 + C)
      have hKM : K ≤ M := Nat.le_max_left K (21 + C)
      have hCM : 21 + C ≤ M := Nat.le_max_right K (21 + C)
      have hmul : K * (f a).length ≤ M * (f a).length := Nat.mul_le_mul_right _ hKM
      simp only [listTimeSum, encodeListBits, List.length_cons, List.length_append]
      calc (16 + ft a + 3 + 2) + listTimeSum ft l
          ≤ (21 + C) + K * (f a).length + M * (encodeListBits f l).length := by omega
        _ ≤ M * 1 + M * (f a).length + M * (encodeListBits f l).length := by omega
        _ = M * ((f a).length + (encodeListBits f l).length + 1) := by ring

@[expose] def tserListPre : List (RAMInstr numRegs) :=
  [.load rI rX, .bin .add rD rX rONE, .load rR rD]

@[expose] def tserListStep {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false]) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConst regQ true o' ++ (A.code (o' + 12) ++
    [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE])

/-- **Tail-position `.list t` serializer (`TSerI`)** using `rI` as countdown and `rR` as cons-cell
cursor. -/
@[expose] def tserList {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false])
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool) :
    TSerI w enc regQ (.list t) π where
  code o :=
    navCode π ++ (tserListPre ++
      (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A) ++
        wrConst regQ false (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))))
  len := (navCode π).length + (3 + ((12 + A.len + 3) + 2 + 12))
  code_length _ := by
    simp [tserListPre, tserListStep, loopC_length, wrConst_length, A.code_length]; omega
  qfree _ :=
    (qfree_navCode π).append ((qfree_lit rfl).append
      ((QFree.cons rfl (((qfree_wrConst regQ true _).append
        ((A.qfree _).append (qfree_lit rfl))).append (qfree_lit rfl))).append
      (qfree_wrConst regQ false _)))
  bits l := encodeListBits A.bits l
  time l := (navCode π).length + 4 + listTimeSum A.time l
  bits_le_time l := by
    have h := encodeListBits_le_time A.bits_le_time l
    omega
  ok {ι spec _ _} M p o hb H R l acc hc := by
    obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
    obtain ⟨hpre, hrest1⟩ := blockAt_app hrest0 (rfl : tserListPre.length = 3)
    have hloopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)).length =
        (12 + A.len + 3) + 2 := by
      simp [tserListStep, loopC_length, wrConst_length, A.code_length]; omega
    obtain ⟨hloop, hfin⟩ := blockAt_app hrest1 hloopLen
    have hloop' : BlockAt p (o + (navCode π).length + 3)
        (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)) := hloop
    have hfin' : BlockAt p (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))
        (wrConst regQ false (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))) := hfin
    obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop'
    have hbodyLen : (tserListStep A (o + (navCode π).length + 3 + 1)).length = 12 + A.len + 3 := by
      simp [tserListStep, wrConst_length, A.code_length]; omega
    rw [hbodyLen] at hbr hj
    set oL := o + (navCode π).length + 3
    obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
    obtain ⟨hb2, hb3⟩ := blockAt_app hbr1 (A.code_length (oL + 1 + 12))
    have hP := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      tserListPre (o + (navCode π).length) hpre) (rfl : _ = 3)).mono'
      (Pre' := fun c => NSerPre w enc regQ hb H R (.list t) l π acc (encodeListBits A.bits l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun c c' => c' = execs tserListPre c) (t' := 3)
      (fun c ⟨hc', hX⟩ => by
        have hxH := hc'.repr.2.2.1
        have hfH := hc'.fitsH
        have hf1 : Fits w (c.data.regs rX + 1) := fits_mono (by rw [hX]; omega) hfH
        simp [tserListPre, SafeAll, Safe, exec, RAMBinOp.eval, hc'.wrPre.one, hf1])
      (fun _ _ _ _ => rfl) le_rfl
    have hRest : ∃ gRest, DetB (spec := spec) w M p oL (((12 + A.len + 3) + 2) + 12)
        (fun d => ∃ p0 : Nat,
          WrPre w regQ acc (encodeListBits A.bits l).length d ∧
          H ≤ d.data.regs rC ∧
          d.data.regs rI = l.length ∧
          d.data.regs rR = cellPtr d.data.mem p0 0 ∧
          (∀ k (hk : k < l.length),
            hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
            Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k))))
        gRest
        (TWrPost w regQ acc (encodeListBits A.bits l))
        (1 + listTimeSum A.time l) := by
      refine det_param _ (fun d => (d.data.mem, d.data.regs))
        (fun mr d => (∃ p0 : Nat,
          WrPre w regQ acc (encodeListBits A.bits l).length d ∧
          H ≤ d.data.regs rC ∧
          d.data.regs rI = l.length ∧
          d.data.regs rR = cellPtr d.data.mem p0 0 ∧
          (∀ k (hk : k < l.length),
            hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
            Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k)))) ∧
          (d.data.mem, d.data.regs) = mr)
        _ (fun _ h => ⟨h, rfl⟩) ?_
      rintro ⟨m0, r0⟩
      let preBits : Nat → List Bool := fun k =>
        (l.take (l.length - k)).flatMap (fun x => true :: A.bits x)
      let remBits : Nat → List Bool := fun k => encodeListBits A.bits (l.drop (l.length - k))
      have hSplitBits : ∀ k, k ≤ l.length →
          preBits k ++ remBits k = encodeListBits A.bits l := by
        intro k _
        have htd : l.take (l.length - k) ++ l.drop (l.length - k) = l := List.take_append_drop _ _
        dsimp only [preBits, remBits]
        conv_rhs => rw [← htd]
        clear htd
        induction (l.take (l.length - k)) with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]
            rw [ih]
      let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
        ∃ p0 : Nat,
          k ≤ l.length ∧
          WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧
          H ≤ r0 rC ∧
          c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) ∧
          c.data.regs rI = k ∧
          c.data.regs rR = cellPtr m0 p0 (l.length - k) ∧
          (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
            c.data.regs i = r0 i) ∧
          (∀ j (hj : j < l.length),
            hb ≤ cellPtr m0 p0 j ∧ cellPtr m0 p0 j + 2 ≤ H ∧
            Repr w enc hb H m0 t (l.get ⟨j, hj⟩) (m0 (cellPtr m0 p0 j)))
      let tBk : Nat → Nat := fun k =>
        if hk : k + 1 ≤ l.length then
          16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3
        else 19
      have hBodyAll : ∀ k, ∃ gBk,
          DetB (spec := spec) w M p (oL + 1) (12 + A.len + 3)
            (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) := by
        intro k
        by_cases hkLe : k + 1 ≤ l.length
        · have hk : l.length - (k + 1) < l.length := by omega
          let idx := l.length - (k + 1)
          let elem := l.get ⟨idx, hk⟩
          let accK := acc ++ preBits (k + 1)
          obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true
            accK (oL + 1) regQ_ge13 hb1
          have h1k := det_keep_reg (reg := rI) hb1 (wrConst_regQ_noWrite_rI true _)
            (DetB.len_eq h1 (wrConst_length _ _ _).symm)
          rw [wrConst_length] at h1k
          obtain ⟨g2, h2⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
            (o := oL + 1 + 12) (len := A.len) (t := A.time elem)
            (fun c1 => NSerPre w enc regQ hb H (c1.data.regs rR) t elem [false] (accK ++ [true])
              (A.bits elem).length c1)
            (fun c1 => c1.data.regs rR)
            (fun Rcur c1 => NSerPre w enc regQ hb H Rcur t elem [false] (accK ++ [true])
              (A.bits elem).length c1 ∧ c1.data.regs rR = Rcur)
            (fun c1 c2 => WrPost w regQ (accK ++ [true]) (A.bits elem) c1 c2 ∧
              c2.data.regs rI = c1.data.regs rI)
            (fun _ h => ⟨h, rfl⟩)
            (fun Rcur => by
              obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p (oL + 1 + 12) hb H Rcur elem
                (accK ++ [true]) hb2
              have hAk := det_keep_reg (reg := rI) hb2 (hA_noRI _)
                (DetB.len_eq hA0 (A.code_length _).symm)
              rw [A.code_length] at hAk
              exact ⟨gA, hAk.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩)
          have h3 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
            [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] ((oL + 1) + (12 + A.len))
            (by rw [← Nat.add_assoc (oL + 1) 12 A.len]; exact hb3)) (rfl : _ = 3)).mono'
            (Pre' := fun c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rR + 2 ≤ H ∧ Fits w H ∧
              1 ≤ c2.data.regs rI ∧ Fits w (c2.data.regs rI))
            (Q' := fun c2 c3 => c3 = execs [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] c2)
            (t' := 3)
            (fun c2 ⟨h1o, hRH, hfH, hI1, hfI⟩ => by
              have hfR1 : Fits w (c2.data.regs rR + 1) := fits_mono (by omega) hfH
              have hfSub : Fits w (c2.data.regs rI - 1) := fits_mono (by omega) hfI
              simp [SafeAll, Safe, exec, RAMBinOp.eval, h1o, hfR1, hfSub])
            (fun _ _ _ _ => rfl) le_rfl
          have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
            have h1' : l.length - k = (l.length - (k + 1)) + 1 := by omega
            rw [h1', ← List.cons_getElem_drop_succ (h := hk)]
            rfl
          have hremLen : (remBits (k + 1)).length = 1 + (A.bits elem).length + (remBits k).length := by
            dsimp only [remBits]
            rw [hremDrop, encodeListBits, List.length_cons, List.length_append]
            omega
          have hpreStep : preBits k = preBits (k + 1) ++ (true :: A.bits elem) := by
            dsimp only [preBits]
            have h1' : l.length - k = idx + 1 := by omega
            rw [h1', List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
              List.flatMap_append, List.flatMap_singleton]
            rfl
          have h1' := h1k.mono' (Pre' := Inv (k + 1))
            (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1 ∧
              c1.data.regs rI = c.data.regs rI)
            (fun c ⟨_, _, hW, _⟩ => wrPre_mono hW (by omega))
            (fun _ _ hcI hq => ⟨hcI, hq⟩) le_rfl
          have h12 := det_seq h1' h2 (fun c _ _ ⟨⟨p0, _, hW, hHC, hm0, hIk, hRk, hfr, hcells⟩,
              hq1, _⟩ => by
            set c1 := g1 c
            have hW1 : WrPre w regQ (accK ++ [true]) ((A.bits elem).length + (remBits k).length) c1 :=
              wrPre_after_post regQ_ge13
                (show WrPre w regQ accK (([true]).length + ((A.bits elem).length + (remBits k).length)) c by
                  simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
            have hrC1 : c1.data.regs rC = r0 rC := by
              rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)]
            have hrR1 : c1.data.regs rR = cellPtr m0 p0 idx := by
              rw [hq1.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hRk]
            have hm1 : c1.data.mem = writeWords m0 (r0 rC) (packBits w (accK ++ [true])) := by
              rw [hq1.2.1, hm0, hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)]
              exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp [accK]))
            have hag1 : AgreeOn hb H m0 c1.data.mem := fun a _ ha => by
              rw [hm1, writeWords_below _ _ _ (by omega)]
            obtain ⟨_, hcpH, hRelem⟩ := hcells idx hk
            have hm1_cp : c1.data.mem (cellPtr m0 p0 idx) = m0 (cellPtr m0 p0 idx) := by
              rw [hm1, writeWords_below _ _ _ (by omega)]
            refine ⟨wrPre_mono hW1 (by omega), rfl, by rw [hrC1]; exact hHC, ?_, ?_⟩
            · simp [NavIn, hrR1]; omega
            · simp only [navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hrR1, hm1_cp]
              exact Repr_stable w enc hag1 t elem _ hRelem)
          have h123 := det_seq h12 h3 (fun c _ _ ⟨⟨⟨p0, _, hW, hHC, _, hIk, hRk, hfr, hcells⟩,
              hq1, hI1⟩, hq2, hI2⟩ => by
            set c2 := g2 (g1 c)
            have hr1_2 : c2.data.regs rONE = 1 := by
              rw [hq2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)]
              exact hW.one
            have hrR_2 : c2.data.regs rR = cellPtr m0 p0 idx := by
              rw [hq2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hq1.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hRk]
            have hrC_0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hfH : Fits w H := fits_mono (by omega) hW.fit
            have hrI_2 : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
            have hll : l.length ≤ (acc ++ encodeListBits A.bits l).length := by
              rw [← hSplitBits (k + 1) hkLe, List.length_append, List.length_append]
              have h1l : (l.take idx).length ≤ (preBits (k + 1)).length := by
                dsimp only [preBits]
                clear *-
                induction (l.take idx) with
                | nil => simp
                | cons _ xs ih => simp [List.flatMap_cons]; omega
              have h2l : (l.drop idx).length ≤ (remBits (k + 1)).length := by
                dsimp only [remBits]
                clear *-
                induction (l.drop idx) with
                | nil => simp [encodeListBits]
                | cons _ xs ih => simp [encodeListBits]; omega
              have hsum : (l.take idx).length + (l.drop idx).length = l.length := by
                rw [← List.length_append, List.take_append_drop]
              omega
            have hfI : Fits w (k + 1) := by
              have hfitAll : Fits w (c.data.regs rC + (acc ++ preBits (k + 1)).length +
                  (remBits (k + 1)).length) := hW.fit
              have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                  (acc ++ encodeListBits A.bits l).length := by
                rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe]
              exact fits_mono (by omega) hfitAll
            exact ⟨hr1_2, by rw [hrR_2]; exact (hcells idx hk).2.1, hfH, by rw [hrI_2]; omega,
              by rw [hrI_2]; exact hfI⟩)
          refine ⟨_, (DetB.len_eq (len' := 12 + A.len + 3) h123 (by omega)).mono' (fun _ h => h)
            (fun c _ _ ⟨⟨⟨⟨p0, _, hW, hHC, hm0, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩, _⟩ => ?_)
            (by dsimp only [tBk, elem, idx]; split_ifs; omega)⟩
          set c2 := g2 (g1 c)
          have hq12 := wrPost_trans regQ_ge13 hW.wpos hq1 hq2
          have hW2 : WrPre w regQ (acc ++ preBits k) (remBits k).length c2 := by
            have hW' := wrPre_after_post regQ_ge13
              (show WrPre w regQ accK (([true] ++ A.bits elem).length + (remBits k).length) c from
                wrPre_mono hW (by simp [hremLen]))
              hq12
            simpa only [accK, hpreStep, List.append_assoc, List.cons_append, List.nil_append] using hW'
          have hr1_2 : c2.data.regs rONE = 1 := by
            rw [hq12.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]
            exact hW.one
          have hrR_2 : c2.data.regs rR = cellPtr m0 p0 idx := by
            rw [hq12.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hRk]
          have hrI_2 : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
          have hm2 : c2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) := by
            rw [hq12.2.1, hm0, hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), hpreStep]
            simp only [accK, List.append_assoc, List.cons_append, List.nil_append]
            exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp))
          have hm2_next : c2.data.mem (cellPtr m0 p0 idx + 1) = m0 (cellPtr m0 p0 idx + 1) := by
            have hcp2 := (hcells idx hk).2.1
            rw [hm2, writeWords_below _ _ _ (by omega)]
          have hcpStep : cellPtr m0 p0 (l.length - k) = m0 (cellPtr m0 p0 idx + 1) := by
            have h1' : l.length - k = idx + 1 := by omega
            rw [h1']
            have hAux : ∀ (n q0 : Nat), cellPtr m0 q0 (n + 1) = m0 (cellPtr m0 q0 n + 1) := by
              intro n
              induction n with
              | zero => intro _; rfl
              | succ n ih => intro q0; exact ih (m0 (q0 + 1))
            exact hAux idx p0
          refine ⟨p0, by omega, ?_, hHC, by simpa [exec] using hm2, ?_, ?_, ?_, hcells⟩
          · obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hW2
            exact ⟨hw0, by simpa [exec, rD, rR, rI, rONE] using ho0,
              by simpa [exec, rD, rR, rI, rZ] using hz0,
              by simpa [exec, rD, rR, rI, rWR] using hwr0,
              by simpa [exec, rD, rR, rI, rC] using hwd0,
              by simpa [exec, rD, rR, rI, regQ] using hl0,
              by simpa [exec, rD, rR, rI, rC] using hf0⟩
          · simp [exec, RAMBinOp.eval, hrI_2, hr1_2]
          · simp [exec, RAMBinOp.eval, hrR_2, hr1_2, hm2_next, hcpStep]
          · intro i i1 i2 i3 i4 i5 i6 i7 i8
            have he3 : (execs [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] c2).data.regs i =
                c2.data.regs i := by simp [exec, i3, i4, i7]
            rw [he3, hq12.2.2 i i1 i2 i3 i4 i5 i6 i8, hfr i i1 i2 i3 i4 i5 i6 i7 i8]
        · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p)
            (oL + 1) (12 + A.len + 3) (tBk k) id (fun _ _ => False)).mono'
            (fun _ ⟨_, hkLe', _⟩ => absurd hkLe' hkLe) (fun _ _ _ h => h.elim) le_rfl⟩
      choose gBk hgBk using hBodyAll
      have hLoop := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := oL)
        (lb := 12 + A.len + 3) (.eq rI rZ) Inv (gB := gBk) (tB := tBk)
        hbr hj
        (fun k c pc' ⟨p0, hk, hW, hHC, hm, hI, hR, hfr, hc0⟩ =>
          ⟨p0, hk, wrPre_goto pc' hW, hHC, hm, hI, hR, hfr, hc0⟩)
        (fun c _ ⟨_, _, hW, _, _, hI0, _⟩ => by simp [condHolds, hI0, hW.zero])
        (fun k c _ ⟨_, _, hW, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero])
        hgBk l.length
      let accEnd := acc ++ preBits 0
      obtain ⟨gF, hF⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false
        accEnd (oL + ((12 + A.len + 3) + 2)) regQ_ge13 hfin'
      have hLF := det_seq hLoop hF
        (fun _ _ _ ⟨_, _, hW, _⟩ => by
          simpa [remBits, Nat.sub_zero, List.drop_length, encodeListBits] using hW)
      rw [wrConst_length] at hLF
      have hTimeBound : loopTSum tBk l.length + 16 ≤ 1 + listTimeSum A.time l := by
        have hAux : ∀ k, k ≤ l.length →
            loopTSum tBk k + 16 ≤ 1 + listTimeSum A.time (l.drop (l.length - k)) := by
          intro k hk
          induction k with
          | zero =>
              simp [loopTSum, List.drop_length, listTimeSum]
          | succ k ih =>
              have hk' : l.length - (k + 1) < l.length := by omega
              have hdrop : l.drop (l.length - (k + 1)) =
                  l.get ⟨l.length - (k + 1), hk'⟩ :: l.drop (l.length - k) := by
                have h1' : l.length - k = (l.length - (k + 1)) + 1 := by omega
                rw [h1', ← List.cons_getElem_drop_succ (h := hk')]
                rfl
              have ih0 := ih (by omega)
              rw [loopTSum, hdrop, listTimeSum]
              have htBk : tBk k = 16 + A.time (l.get ⟨l.length - (k + 1), hk'⟩) + 3 := by
                dsimp only [tBk]; split_ifs; rfl
              rw [htBk]
              omega
        simpa using hAux l.length le_rfl
      refine ⟨_, hLF.mono'
        (fun d ⟨⟨p0, hW, hHC, hIl, hRp, hcells⟩, hmr⟩ => by
          cases hmr
          refine ⟨p0, le_rfl, ?_, hHC, ?_, hIl, by rw [Nat.sub_self]; exact hRp,
            fun _ _ _ _ _ _ _ _ _ => rfl, hcells⟩
          · simpa [preBits, remBits] using hW
          · simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
            exact (writeWords_self hW.words).symm)
        (fun d _ ⟨_, hmr⟩ ⟨⟨_, _, hW0, _, hmL, _, _, hfrL, _⟩, hqF⟩ _ => ?_)
        hTimeBound⟩
      cases hmr
      have heqBits : accEnd ++ [false] = acc ++ encodeListBits A.bits l := by
        have hs := hSplitBits 0 (Nat.zero_le _)
        simpa [accEnd, remBits, Nat.sub_zero, List.drop_length, encodeListBits, List.append_assoc]
          using congrArg (acc ++ ·) hs
      refine ⟨by rw [hqF.1, heqBits], ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
      · have hrCL : (loopGSum oL (oL + (12 + A.len + 3) + 2) gBk l.length d).data.regs rC = d.data.regs rC :=
          hfrL rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        rw [hqF.2.1, hrCL, hmL, heqBits]
        exact writeWords_writeWords_le _ _ (packBits_length_mono hW0.wpos (by
          rw [← heqBits]; simp [accEnd]))
      · rw [hqF.2.2 i i1 i2 i3 i4 i5 i6 i8, hfrL i i1 i2 i3 i4 i5 i6 i7 i8]
    obtain ⟨gRest, hRest0⟩ := hRest
    have hPR := det_seq hP hRest0 (fun c _ ⟨hc', hX⟩ rfl => by
      obtain ⟨_, _, hxH, hlenM, _, hcells⟩ := hc'.repr
      set hdr := navFrom c.data.mem R π
      refine ⟨c.data.mem (hdr + 1), ?_, by simpa [tserListPre, exec] using hc'.hpLeC, ?_, ?_, ?_⟩
      · obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hc'.wrPre
        exact ⟨hw0, by simpa [tserListPre, exec, rI, rD, rR, rONE] using ho0,
          by simpa [tserListPre, exec, rI, rD, rR, rZ] using hz0,
          by simpa [tserListPre, exec, rI, rD, rR, rWR] using hwr0,
          by simpa [tserListPre, exec, rI, rD, rR, rC] using hwd0,
          by simpa [tserListPre, exec, rI, rD, rR, regQ] using hl0,
          by simpa [tserListPre, exec, rI, rD, rR, rC] using hf0⟩
      · simp [tserListPre, exec, hX, hdr, hlenM]
      · simp [tserListPre, exec, RAMBinOp.eval, hc'.wrPre.one, hX, hdr, cellPtr]
      · simpa [tserListPre, exec] using hcells)
    have hPR' := DetB.len_eq (len' := 3 + ((12 + A.len + 3) + 2 + 12))
      (hPR.mono' (Q' := TWrPost w regQ acc (encodeListBits A.bits l))
        (fun _ h => h) (fun c _ _ ⟨_, hq⟩ => by
          obtain ⟨hl, hm, hr⟩ := hq
          refine ⟨hl, by simpa [tserListPre, exec, rI, rD, rR, rC] using hm,
            fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
          rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]
          simp [tserListPre, exec, i3, i4, i7]) le_rfl) (by omega)
    exact ⟨_, (det_after_navTSer regQ_ge13 hnav hPR').mono'
      (t' := (navCode π).length + 4 + listTimeSum A.time l)
      (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- `flatSer` specialized to `atomicSig ℓ Pt` with explicit `w` and `aEnc ℓ Pt`. -/
@[expose] def flatNSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    NSerI w (aEnc ℓ Pt) regQ t π :=
  flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht π

theorem flatNSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool)
    (v : t.denote) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).bits v =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (tyFlat_noTbl t ht)) v := by
  rw [sLay_layEnc]
  exact flatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht π v

/-- Tail-position serializer for `fsRecvStT = .prod BV256 (.prod .nat (.list (.prod .nat BV256)))`. -/
@[expose] def fsRecvStTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (π : List Bool) :
    TSerI w (aEnc ℓ Pt) regQ (fsRecvStT (ℓ := ℓ) (Pt := Pt)) π :=
  tserProd regQ_ge13
    (flatNSer w BV256 (rfl : tyFlat _ = true) (π ++ [false]))
    (tserProd regQ_ge13
      (flatNSer w .nat (rfl : tyFlat _ = true) ((π ++ [true]) ++ [false]))
      (tserList (flatNSer w (.prod .nat BV256) (rfl : tyFlat _ = true) [false])
        (flatSer_noWrite_rI (.prod .nat BV256) (rfl : tyFlat _ = true) [false])
        ((π ++ [true]) ++ [true])))

private theorem encodeListBits_pair_nat_bv256 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    ∀ sk : List (ℕ × BitVec 256),
      encodeListBits
        (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).bits
        sk = BitCodec.encode sk
  | [] => rfl
  | p :: sk => by
      dsimp only [encodeListBits]
      erw [flatNSer_bits, encodeListBits_pair_nat_bv256 w sk, sLay_layEnc]
      rfl

theorem fsRecvStTSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (π : List Bool) (v : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).bits v = BitCodec.encode (fsRecvStOfV v) := by
  rcases v with ⟨ck, idx, sk⟩
  dsimp only [fsRecvStTSer, tserProd, tserList]
  erw [flatNSer_bits, flatNSer_bits, encodeListBits_pair_nat_bv256, sLay_layEnc, sLay_layEnc]
  rfl

/-- Root `TSerI` for `.opt fsRecvStT` (`π = []`), invoked on each `tblWord` entry of `fig8StT`. -/
@[expose] def optRecvSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    TSerI w (aEnc ℓ Pt) regQ (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) [] :=
  tserOpt regQ_ge13 (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w [false])

theorem optRecvSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (o : Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits o = BitCodec.encode (o.map fsRecvStOfV) := by
  cases o with
  | none => rfl
  | some rs =>
      dsimp only [optRecvSer, tserOpt]
      rw [fsRecvStTSer_bits]
      rfl

theorem optRecvSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (o : Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (optRecvSer (ℓ := ℓ) (Pt := Pt) w).time o ≤
      87 * ((optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits o).length + 99 := by
  cases o with
  | none =>
      have h : (optRecvSer (ℓ := ℓ) (Pt := Pt) w).time none = 19 := rfl
      rw [h]
      simp [optRecvSer, tserOpt]
  | some rs =>
      rcases rs with ⟨ck, idx, sk⟩
      have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 BV256 rfl
        ([false] ++ [false]) ck
      have h2 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .nat rfl
        (([false] ++ [true]) ++ [false]) idx
      have h1c : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) ([false] ++ [false]) = 20 := rfl
      have h2c : flatTimeConst (Ty.nat (S := atomicSig ℓ Pt))
          (([false] ++ [true]) ++ [false]) = 46 := rfl
      rw [h1c] at h1
      rw [h2c] at h2
      have hSkElem : ∀ p : (Ty.prod .nat (BV256 (ℓ := ℓ) (Pt := Pt))).denote,
          (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).time p ≤
            48 * ((flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).bits p).length +
              65 := by
        intro p
        have hp := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.prod .nat BV256)
          rfl [false] p
        have hpc : flatTimeConst (Ty.prod .nat (BV256 (ℓ := ℓ) (Pt := Pt))) [false] = 65 := rfl
        rwa [hpc] at hp
      have h3 := listTimeSum_le_linear hSkElem sk
      have hm : max 48 (21 + 65) = 86 := rfl
      rw [hm] at h3
      have hnav : (navCode ([false] ++ [true] ++ [true])).length = 6 := rfl
      have hnav0 : (navCode ([] : List Bool)).length = 1 := rfl
      dsimp only [optRecvSer, tserOpt, fsRecvStTSer, tserProd, tserList, flatNSer] at h1 h2 h3 ⊢
      rw [hnav0, hnav]
      simp only [List.length_cons, List.length_append]
      omega

end TailSer

/-! ### 4-Scratch-Word `TSer4` (`[H, H + 4)`) and `tblLookupCode` / `fig8SmRTSer` -/

section TailSer4

/-- Entry invariant for a serializer permitted to use the 4 scratch words `[H, H + 4)` immediately
above the heap `[hb, H)` while writing packed output words at `rC ≥ H + 4`. -/
structure NSerPre4 {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (hb H R : Nat) (t : Ty S) (v : t.denote) (π acc : List Bool)
    (m : Nat) (c : RAMCfg numRegs) : Prop where
  base : NSerPre w enc lenR hb H R t v π acc m c
  hpEq : c.data.regs regHp = H
  hp4LeC : H + 4 ≤ c.data.regs rC

/-- Exit postcondition of a `TSer4` serializer: identical to `TWrPost`, except `[H, rC)` may have
been used as scratch memory (`[0, H)` and `[rC, ∞)` agree with `writeWords`). -/
@[expose] def TWrPost4 (w H : Nat) (lenR : Fin numRegs) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
    (∀ a, (a < H ∨ c.data.regs rC ≤ a) →
      c'.data.mem a = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) a) ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
      c'.data.regs i = c.data.regs i

private theorem tWrPost4_of_tWrPost {w H : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (h : TWrPost w lenR acc new c c') :
    TWrPost4 w H lenR acc new c c' :=
  ⟨h.1, fun a _ => congrFun h.2.1 a, h.2.2⟩

private theorem tWrPost4_data {w H : Nat} {lenR : Fin numRegs} {acc new : List Bool}
    {c d c' d' : RAMCfg numRegs} (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : TWrPost4 w H lenR acc new d d') : TWrPost4 w H lenR acc new c c' := by
  simp only [TWrPost4, hc, hc']
  exact h

private theorem tWrPost4_after_nav {w H : Nat} {lenR : Fin numRegs} {π acc new : List Bool}
    {c c' : RAMCfg numRegs} (h1 : c.data.regs rONE = 1)
    (hp : TWrPost4 w H lenR acc new (execs (navCode π) c) c') :
    TWrPost4 w H lenR acc new c c' := by
  have hd := navCode_data π c h1
  obtain ⟨hl, hm, hr⟩ := hp
  refine ⟨hl, fun a ha => ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
  · have ha' : a < H ∨ (execs (navCode π) c).data.regs rC ≤ a := by simpa [hd] using ha
    simpa [hd] using hm a ha'
  · rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]
    simp [hd, i1]

private theorem tWrPost4_trans {w H : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {acc bs₁ bs₂ : List Bool} {c c₁ c₂ : RAMCfg numRegs} (hw : 0 < w)
    (hH4 : H + 4 ≤ c.data.regs rC)
    (hp₁ : TWrPost4 w H lenR acc bs₁ c c₁) (hp₂ : TWrPost4 w H lenR (acc ++ bs₁) bs₂ c₁ c₂) :
    TWrPost4 w H lenR acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, hmem₁, hregs₁⟩ := hp₁
  obtain ⟨hlen₂, hmem₂, hregs₂⟩ := hp₂
  have hrC := hregs₁ rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (lenR_ne h13 (by decide)).symm
  refine ⟨by rw [hlen₂, List.append_assoc], fun a ha => ?_,
    fun i h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  · have ha₁ : a < H ∨ c₁.data.regs rC ≤ a := by rwa [hrC]
    rw [hmem₂ a ha₁, hrC, List.append_assoc]
    rcases ha with haH | haC
    · rw [writeWords_below _ _ _ (by omega), hmem₁ a (Or.inl haH),
        writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
    · set ws₁ := packBits w (acc ++ bs₁)
      set ws₂ := packBits w (acc ++ (bs₁ ++ bs₂))
      have hle : ws₁.length ≤ ws₂.length := by
        dsimp only [ws₁, ws₂]
        rw [← List.append_assoc]
        exact packBits_length_mono hw (by simp)
      by_cases hin : a < c.data.regs rC + ws₂.length
      · have hi : a - c.data.regs rC < ws₂.length := by omega
        have heq : c.data.regs rC + (a - c.data.regs rC) = a := by omega
        rw [← heq, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
      · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hmem₁ a (Or.inr haC),
          writeWords_out _ _ _ _ (Or.inr (by omega)),
          writeWords_out _ _ _ _ (Or.inr (by omega))]
  · rw [hregs₂ i h1 h2 h3 h4 h5 h6 h7 h8, hregs₁ i h1 h2 h3 h4 h5 h6 h7 h8]

private theorem nserPre4_after_wrPost {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc bs₁ : List Bool} {m₂ : Nat} {c c₁ : RAMCfg numRegs}
    (hw : WrPre w lenR acc (bs₁.length + m₂) c)
    (hroot : c.data.regs rR = R)
    (hhp : c.data.regs regHp = H)
    (hH4 : H + 4 ≤ c.data.regs rC)
    (hnav : NavIn c.data.mem H R π)
    (hrepr : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hp₁ : WrPost w lenR acc bs₁ c c₁) :
    NSerPre4 w enc lenR hb H R t v π (acc ++ bs₁) m₂ c₁ := by
  have hbase := nserPre_after_post h13 hw hroot (by omega) hnav hrepr hp₁
  have hrHp := hp₁.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (lenR_ne h13 (by decide)).symm
  have hrC := hp₁.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (lenR_ne h13 (by decide)).symm
  exact ⟨hbase, hrHp.trans hhp, by rwa [hrC]⟩

/-- 4-scratch-word native bit-stream serializer (`[H, H + 4)` available as scratch). -/
structure TSer4 {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : t.denote → List Bool
  time : t.denote → Nat
  bits_le_time : ∀ v, (bits v).length ≤ time v
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (NSerPre4 w enc lenR hb H R t v π acc (bits v).length) g
      (TWrPost4 w H lenR acc (bits v)) (time v)

/-- Every `TSerI` lifts directly to `TSer4`. -/
@[expose] def ofTSerI {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : TSerI w enc lenR t π) :
    TSer4 w enc lenR t π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits := A.bits
  time := A.time
  bits_le_time := A.bits_le_time
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    exact ⟨g, hg.mono' (fun _ h => h.base) (fun _ _ _ hq => tWrPost4_of_tWrPost hq) le_rfl⟩

private theorem det_after_navTSer4 {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc new : List Bool} {m o L T : Nat} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre4 w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (TWrPost4 w H lenR acc new) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre4 w enc lenR hb H R t v π acc m)
      (fun c => g (execs (navCode π) c))
      (TWrPost4 w H lenR acc new) ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre4 w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCode_safe w H hc.base.fitsH π c hc.base.wrPre.one
      (hc.base.root ▸ hc.base.navIn))
    (fun _ _ _ hq => hq) le_rfl
  exact (det_seq hA hrest (fun c _ hc _ => by
      have hd := navCode_data π c hc.base.wrPre.one
      obtain ⟨hb', hX⟩ := nserPre_after_nav h13 hc.base
      exact ⟨⟨hb', by simpa [hd, rX, regHp] using hc.hpEq,
        by simpa [hd, rX, rC] using hc.hp4LeC⟩, hX⟩)).mono'
    (fun _ h => h) (fun _ _ hc hq => tWrPost4_after_nav hc.base.wrPre.one hq.2) le_rfl

/-- Product where `A : NSerI` precedes `B : TSer4`. -/
@[expose] def tser4Prod {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSer4 w enc lenR u (π ++ [true])) :
    TSer4 w enc lenR (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by
    have h1 := A.bits_le_time v.1
    have h2 := B.bits_le_time v.2
    simp only [List.length_append]; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨g1, h1⟩ := A.ok (spec := spec) M p o hb H R v.1 acc hb1
    have h1' := h1.mono'
      (Pre' := NSerPre4 w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
      (fun _ hc' => by
        obtain ⟨_, _, hxH, hr1, _⟩ := hc'.base.repr
        refine ⟨wrPre_mono hc'.base.wrPre (by simp), hc'.base.root, hc'.base.hpLeC,
          navIn_append _ _ _ _ false hc'.base.navIn (by simp; omega), ?_⟩
        rw [navFrom_append]; simpa using hr1)
      (fun _ _ _ hq => hq) le_rfl
    obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
    have h12 := det_seq h1' h2 (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.base.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact nserPre4_after_wrPost h13 (hlen ▸ hc'.base.wrPre) hc'.base.root hc'.hpEq hc'.hp4LeC
        (navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ =>
        tWrPost4_trans h13 hc'.base.wrPre.wpos hc'.hp4LeC
          (tWrPost4_of_tWrPost (tWrPost_of_wrPost hq1)) hq2)
      le_rfl⟩

/-- `Option t` for `A : TSer4`. -/
@[expose] def tser4Opt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSer4 w enc lenR t (π ++ [false])) : TSer4 w enc lenR (.opt t) π where
  code o :=
    navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => wrConst lenR true o' ++ A.code (o' + 12))
      (fun o' => wrConst lenR false o')
  len := (navCode π).length + ((12 + A.len) + 2 + 12)
  code_length _ := by simp [iteC, wrConst_length, A.code_length]; omega
  qfree _ := (qfree_navCode π).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (A.qfree _))
    (fun _ => qfree_wrConst lenR false _))
  bits
    | none => [false]
    | some a => true :: A.bits a
  time
    | none => (navCode π).length + 18
    | some a => (navCode π).length + 18 + A.time a
  bits_le_time
    | none => by simp
    | some a => by have := A.bits_le_time a; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
      simp [wrConst_length, A.code_length]
    have hTLen : (wrConst lenR false
        (o + (navCode π).length + (wrConst lenR true (o + (navCode π).length + 1) ++
          A.code (o + (navCode π).length + 1 + 12)).length + 2)).length = 12 :=
      wrConst_length _ _ _
    cases v with
    | none =>
        obtain ⟨g0, h0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false
          acc _ h13 hT
        have h0' := DetB.len_eq h0 hTLen
        have hI := det_ite_true (.eq rX rZ)
          (Pre := fun c => NSerPre4 w enc lenR hb H R (.opt t) none π acc 1 c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj h0'
          (fun c _ ⟨hc', hX⟩ => by
            have hrep : navFrom c.data.mem R π = 0 := hc'.base.repr
            simp [condHolds, hX, hrep, hc'.base.wrPre.zero])
          (fun c _ ⟨hc', _⟩ => wrPre_goto _ hc'.base.wrPre)
        have hI' : DetB (spec := spec) w M p (o + (navCode π).length) ((12 + A.len) + 2 + 12)
            (fun c => NSerPre4 w enc lenR hb H R (.opt t) none π acc 1 c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost4 w H lenR acc [false]) 18 :=
          DetB.len_eq (hI.mono' (Q' := TWrPost4 w H lenR acc [false]) (t' := 18) (fun _ h => h)
            (fun c _ _ hq =>
              tWrPost4_of_tWrPost (tWrPost_of_wrPost (wrPost_data (goto_data c _).symm rfl hq)))
            (by decide))
            (by simp [wrConst_length, A.code_length])
        exact ⟨_, det_after_navTSer4 h13 hnav hI'⟩
    | some a =>
        obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
        obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true
          acc _ h13 hE1
        have h1' := (DetB.len_eq h1 (wrConst_length _ _ _)).mono'
          (Pre' := NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
          (fun _ hc' => wrPre_mono hc'.base.wrPre (by omega)) (fun _ _ _ hq => hq) le_rfl
        obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
        have h12 := det_seq h1' h2 (fun c _ hc' hq1 => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.base.repr
          exact nserPre4_after_wrPost h13
            (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.base.wrPre)
            hc'.base.root hc'.hpEq hc'.hp4LeC
            (navIn_append _ _ _ _ false hc'.base.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        have h12' := DetB.len_eq (h12.mono' (fun _ h => h)
          (fun _ _ hc' ⟨hq1, hq2⟩ =>
            tWrPost4_trans h13 hc'.base.wrPre.wpos hc'.hp4LeC
              (tWrPost4_of_tWrPost (tWrPost_of_wrPost hq1)) hq2)
          le_rfl) hELen.symm
        have hI := det_ite_false (.eq rX rZ)
          (Pre := fun c => NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc
              (1 + (A.bits a).length) c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj h12'
          (fun c _ ⟨hc', hX⟩ => by
            have hpos : 0 < navFrom c.data.mem R π := hc'.base.repr.1
            simp only [condHolds, decide_eq_false_iff_not, hX, hc'.base.wrPre.zero]; omega)
          (fun c _ ⟨hc', _⟩ => ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
            hc'.base.navIn, hc'.base.repr⟩, hc'.hpEq, hc'.hp4LeC⟩)
        have hI' : DetB (spec := spec) w M p (o + (navCode π).length) ((12 + A.len) + 2 + 12)
            (fun c => NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost4 w H lenR acc (true :: A.bits a)) (18 + A.time a) :=
          DetB.len_eq (hI.mono' (Q' := TWrPost4 w H lenR acc (true :: A.bits a))
            (t' := 18 + A.time a) (fun _ h => h)
            (fun c _ _ hq => tWrPost4_data (goto_data c _).symm (goto_data _ _) hq)
            (by omega)) (by simp [wrConst_length, A.code_length])
        exact ⟨_, (det_after_navTSer4 h13 hnav hI').mono'
          (t' := (navCode π).length + 18 + A.time a)
          (fun _ h => ⟨h.base.mono (by simp; omega), h.hpEq, h.hp4LeC⟩)
          (fun _ _ _ hq => hq) (by omega)⟩

/-- Untagged `.sum t u` for `TSer4`. -/
@[expose] def tser4UntaggedSum {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSer4 w enc lenR t (π ++ [true])) (B : TSer4 w enc lenR u (π ++ [true])) :
    TSer4 w enc lenR (.sum t u) π where
  code o :=
    navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => B.code o')
      (fun o' => A.code o'))
  len := (navCode π).length + (1 + (B.len + 2 + A.len))
  code_length _ := by simp [iteC, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => B.qfree _) (fun _ => A.qfree _)))
  bits
    | .inl a => A.bits a
    | .inr b => B.bits b
  time
    | .inl a => (navCode π).length + 4 + A.time a
    | .inr b => (navCode π).length + 4 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; simp only; omega
    | .inr b => by have := B.bits_le_time b; simp only; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCode π).length)
        ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    rw [B.code_length, A.code_length] at hj
    rw [B.code_length] at hbr hT
    set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (t' := 1) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q)
      le_rfl
    have hLoadPre : ∀ c,
        NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits c →
        c.data.regs rX = navFrom c.data.mem R π →
        NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
        (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
      intro c hc' hX
      have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
      refine ⟨⟨⟨⟨hc'.base.wrPre.wpos, by simp [exec, hc'.base.wrPre.one],
        by simp [exec, hc'.base.wrPre.zero], by simp [exec, hc'.base.wrPre.wr],
        by simpa [exec] using hc'.base.wrPre.words,
        by simp [exec, hneL, hc'.base.wrPre.len],
        by simpa [exec] using hc'.base.wrPre.fit⟩,
        by simp [exec, hc'.base.root], by simpa [exec] using hc'.base.hpLeC,
        by simpa [exec] using hc'.base.navIn, by simpa [exec] using hc'.base.repr⟩,
        by simpa [exec, rT, regHp] using hc'.hpEq,
        by simpa [exec, rT, rC] using hc'.hp4LeC⟩,
        by simp [exec, hX]⟩
    cases v with
    | inl a =>
        obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p _ hb H R a acc hT
        have hI := det_ite_true (.eq rT rZ)
          (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          hbr hj hA0
          (fun c _ ⟨hc', hT0⟩ => by
            have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.base.repr.2.2.2.1
            simp [condHolds, hT0, htag, hc'.base.wrPre.zero])
          (fun c _ ⟨hc', _⟩ => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.base.repr
            refine ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
              navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega), ?_⟩,
              hc'.hpEq, hc'.hp4LeC⟩
            rw [navFrom_append]; simpa using hr)
        have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        have hLI' : DetB (spec := spec) w M p (o + (navCode π).length)
            (1 + (B.len + 2 + A.len))
            (fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost4 w H lenR acc (A.bits a)) (4 + A.time a) :=
          hLI.mono' (Q' := TWrPost4 w H lenR acc (A.bits a)) (t' := 4 + A.time a)
            (fun _ h => h) (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := tWrPost4_data (goto_data _ _).symm rfl hq.2
              refine ⟨hl, fun x hx => ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
              · simpa [exec] using hm x (by simpa [exec] using hx)
              · rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [exec, i2]) (by omega)
        exact ⟨_, (det_after_navTSer4 h13 hnav hLI').mono'
          (t' := (navCode π).length + 4 + A.time a)
          (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩
    | inr b =>
        obtain ⟨gB, hB0⟩ := B.ok (spec := spec) M p _ hb H R b acc hE
        have hI := det_ite_false (.eq rT rZ)
          (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          hbr hj hB0
          (fun c _ ⟨hc', hT0⟩ => by
            have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.base.repr.2.2.2.1
            simp [condHolds, hT0, htag, hc'.base.wrPre.zero])
          (fun c _ ⟨hc', _⟩ => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.base.repr
            refine ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
              navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega), ?_⟩,
              hc'.hpEq, hc'.hp4LeC⟩
            rw [navFrom_append]; simpa using hr)
        have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        have hLI' : DetB (spec := spec) w M p (o + (navCode π).length)
            (1 + (B.len + 2 + A.len))
            (fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (TWrPost4 w H lenR acc (B.bits b)) (4 + B.time b) :=
          hLI.mono' (Q' := TWrPost4 w H lenR acc (B.bits b)) (t' := 4 + B.time b)
            (fun _ h => h) (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := tWrPost4_data (goto_data _ _).symm (goto_data _ _) hq.2
              refine ⟨hl, fun x hx => ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
              · simpa [exec] using hm x (by simpa [exec] using hx)
              · rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]; simp [exec, i2]) (by omega)
        exact ⟨_, (det_after_navTSer4 h13 hnav hLI').mono'
          (t' := (navCode π).length + 4 + B.time b)
          (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- Shift `regOut` and `regC` (`= rC`) to `regHp + 4` using constant `1`, leaving `[regHp, regHp + 4)`
available as scratch words without advancing `regHp`. -/
@[expose] def fig8SerShiftPre : List (RAMInstr numRegs) :=
  [.const rT 1,
   .bin .add regOut regHp rT,
   .bin .add regOut regOut rT,
   .bin .add regOut regOut rT,
   .bin .add regOut regOut rT,
   .copy regC regOut]

theorem fig8SerShiftPre_length : fig8SerShiftPre.length = 6 := rfl

/-- Root phase-serializer block around `S0 : TSer4 w enc regQ t []` (`11 + S0.len` instructions). -/
@[expose] def nwTSer4Code {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSer4 w enc regQ t []) (src : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  fig8SerShiftPre ++ (nwSerPre w src regQ ++ S0.code (o + 11))

theorem nwTSer4Code_length {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSer4 w enc regQ t []) (src : Fin numRegs) (o : Nat) :
    (nwTSer4Code S0 src o).length = 11 + S0.len := by
  simp [nwTSer4Code, fig8SerShiftPre_length, nwSerPre_length, S0.code_length]; omega

private theorem unpackWords_congr_ge (w base n : Nat) (m₁ m₂ : Nat → Nat)
    (h : ∀ a, base ≤ a → m₁ a = m₂ a) :
    unpackWords w m₁ base n = unpackWords w m₂ base n := by
  unfold unpackWords
  congr 2
  funext i
  rw [h (base + i) (Nat.le_add_right base i)]

/-- **`nwTSer4Code S0 regX` meets `SpkExtCode.SerNatOKP`**, emitting exact `S0.bits v` with zero
heap growth (`c'.data.regs regHp = c.data.regs regHp`). -/
theorem serNatOKP_of_nwTSer4Code {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSer4 w enc regQ t [])
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (11 + S0.time v) ≤ tS)
    (hc : BlockAt p o (nwTSer4Code S0 regX o)) :
    SerNatOKP (spec := spec) w M enc p o (11 + S0.len) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_⟩
  have hvtS := htS v hvP
  have hbt := S0.bits_le_time v
  obtain ⟨hShift, hrest⟩ := blockAt_app hc fig8SerShiftPre_length
  obtain ⟨hbP, hbS⟩ := blockAt_app hrest (nwSerPre_length w regX regQ)
  rw [show o + 6 + 5 = o + 11 by omega] at hbS
  have h1fit : Fits w 1 := fits_one hw
  have hS1 : DetB (spec := spec) w M p o 6
      (SerNatPre w enc HB Hmax tS t v Extra)
      (execs fig8SerShiftPre) (fun c c' => c' = execs fig8SerShiftPre c) 6 :=
    (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) fig8SerShiftPre o hShift)
      fig8SerShiftPre_length).mono'
      (fun c ⟨_, _, _, _, hHm, hFit, _⟩ => by
        have hf4 : Fits w (c.data.regs regHp + 4) := fits_mono (by omega) hFit
        have hf3 : Fits w (c.data.regs regHp + 3) := fits_mono (by omega) hf4
        have hf2 : Fits w (c.data.regs regHp + 2) := fits_mono (by omega) hf4
        have hf1 : Fits w (c.data.regs regHp + 1) := fits_mono (by omega) hf4
        simp only [regHp] at hf1 hf2 hf3 hf4
        simp [fig8SerShiftPre, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
          regHp, regOut, regC, rT, h1fit, hf1, hf2, hf3, hf4])
      (fun _ _ _ _ => rfl) le_rfl
  have hS2 : DetB (spec := spec) w M p (o + 6) 5
      (fun _ => True)
      (execs (nwSerPre w regX regQ)) (fun d d' => d' = execs (nwSerPre w regX regQ) d) 5 :=
    (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      (nwSerPre w regX regQ) (o + 6) hbP) (nwSerPre_length w regX regQ)).mono'
      (fun d _ => nwSerPre_safe hw regX regQ d)
      (fun _ _ _ _ => rfl) le_rfl
  obtain ⟨gMid, hMid⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + 11) (len := S0.len) (t := S0.time v)
    (fun d => NSerPre4 w enc regQ HB (d.data.regs regHp) (d.data.regs rR) t v [] []
      (S0.bits v).length d)
    (fun d => (d.data.regs regHp, d.data.regs rR))
    (fun hr d => NSerPre4 w enc regQ HB hr.1 hr.2 t v [] [] (S0.bits v).length d ∧
      (d.data.regs regHp, d.data.regs rR) = hr)
    (fun d c' => TWrPost4 w (d.data.regs regHp) regQ [] (S0.bits v) d c')
    (fun _ h => ⟨h, rfl⟩)
    (fun hr => by
      obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p (o + 11) HB hr.1 hr.2 v [] hbS
      exact ⟨g, hg.mono' (fun _ h => h.1) (fun d _ ⟨_, hEq⟩ hq _ => by
        have hHp : d.data.regs regHp = hr.1 := congrArg Prod.fst hEq
        rwa [hHp]) le_rfl⟩)
  have h12 := DetB.len_eq (len' := 11) (det_seq hS1 hS2 (fun _ _ _ _ => trivial)) rfl
  have h123 := det_seq h12 hMid (fun c _ ⟨hR, _, _, _, hHm, hFit, _⟩ ⟨rfl, rfl⟩ => by
    set d0 := execs fig8SerShiftPre c
    set d1 := execs (nwSerPre w regX regQ) d0
    have hd0_mem : d0.data.mem = c.data.mem := rfl
    have hd0_hp : d0.data.regs regHp = c.data.regs regHp := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, regHp, regOut, regC, rT]
    have hd0_X : d0.data.regs regX = c.data.regs regX := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, regX, regOut, regC, rT]
    have hd0_C : d0.data.regs rC = c.data.regs regHp + 4 := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
    have rHp1 : d1.data.regs regHp = c.data.regs regHp :=
      (ro1 regHp (by decide) (by decide) (by decide) (by decide)
        (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_hp
    have rC1 : d1.data.regs rC = c.data.regs regHp + 4 :=
      (ro1 rC (by decide) (by decide) (by decide) (by decide)
        (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_C
    have hW0 : WordsAt d1.data.mem (d1.data.regs rC) (packBits w []) := by
      intro _ hk
      have h0 : wordsFor w 0 = 0 := by
        simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
      have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
      simp [h0] at hk'
    refine ⟨⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, ?_⟩, rfl, ?_, trivial, ?_⟩, rfl, ?_⟩
    · rw [rC1, List.length_nil]; exact fits_mono (by omega) hFit
    · rw [rHp1, rC1]; omega
    · rw [rHp1, m1, hd0_mem, rR1, hd0_X]; exact hR
    · rw [rHp1, rC1])
  refine ⟨_, h123.mono (fun _ h => h) (fun c c' ⟨_, hpre⟩ ⟨hpc', hc', ⟨_, hq⟩⟩ => ?_)
    (by omega)⟩
  subst hc'
  obtain ⟨_, _, _, _, hHm, hFit, _⟩ := hpre
  set d0 := execs fig8SerShiftPre c
  set d1 := execs (nwSerPre w regX regQ) d0
  obtain ⟨m1, _, _, _, _, _, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
  have hd0_mem : d0.data.mem = c.data.mem := rfl
  have hd0_hp : d0.data.regs regHp = c.data.regs regHp := by
    simp [d0, fig8SerShiftPre, exec, RAMData.set, regHp, regOut, regC, rT]
  have hd0_out : d0.data.regs regOut = c.data.regs regHp + 4 := by
    simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, regOut, regC, regHp, rT]
  have hd0_C : d0.data.regs rC = c.data.regs regHp + 4 := by
    simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
  have hd0_fp : d0.data.regs regFp = c.data.regs regFp := by
    simp [d0, fig8SerShiftPre, exec, RAMData.set, regFp, regOut, regC, rT]
  have hd0_st : d0.data.regs regSt = c.data.regs regSt := by
    simp [d0, fig8SerShiftPre, exec, RAMData.set, regSt, regOut, regC, rT]
  have rHp1 : d1.data.regs regHp = c.data.regs regHp :=
    (ro1 regHp (by decide) (by decide) (by decide) (by decide)
      (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_hp
  have rOut1 : d1.data.regs regOut = c.data.regs regHp + 4 :=
    (ro1 regOut (by decide) (by decide) (by decide) (by decide)
      (by decide : regQ ≠ regOut).symm).trans hd0_out
  have rC1 : d1.data.regs rC = c.data.regs regHp + 4 :=
    (ro1 rC (by decide) (by decide) (by decide) (by decide)
      (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_C
  have rFp1 : d1.data.regs regFp = c.data.regs regFp :=
    (ro1 regFp (by decide) (by decide) (by decide) (by decide)
      (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_fp
  have rSt1 : d1.data.regs regSt = c.data.regs regSt :=
    (ro1 regSt (by decide) (by decide) (by decide) (by decide)
      (by decide : regQ ≠ regSt).symm).trans hd0_st
  set c2 := gMid d1
  have rOut2 : c2.data.regs regOut = c.data.regs regHp + 4 :=
    (hq.2.2 regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans rOut1
  have rHp2 : c2.data.regs regHp = c.data.regs regHp :=
    (hq.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans rHp1
  have rFp2 : c2.data.regs regFp = c.data.regs regFp :=
    (hq.2.2 regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans rFp1
  have rSt2 : c2.data.regs regSt = c.data.regs regSt :=
    (hq.2.2 regSt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans rSt1
  have rLen2 : c2.data.regs regLen = (S0.bits v).length := by
    rw [regLen_eq_regQ, hq.1, List.nil_append]
  have hwfLe : wordsFor w (S0.bits v).length ≤ (S0.bits v).length :=
    wordsFor_le_self w (S0.bits v).length
  refine ⟨hpc', ?_, ?_, ?_, rHp2, rFp2, rSt2, fun a ha => ?_⟩
  · simp only [haltOut]
    rw [rOut2, rLen2]
    have hcongr := unpackWords_congr_ge w (c.data.regs regHp + 4) (S0.bits v).length
      c2.data.mem (writeWords c.data.mem (c.data.regs regHp + 4) (packBits w (S0.bits v)))
      (fun a ha4 => by
        have hm := hq.2.1 a (Or.inr (by rwa [rC1]))
        rw [List.nil_append, m1, hd0_mem, rC1] at hm
        exact hm)
    rw [hcongr]
    exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp + 4) (S0.bits v)
  · rw [rOut2, rLen2]
    exact fits_mono (by omega) hFit
  · rw [rLen2]; omega
  · have hm := hq.2.1 a (Or.inl (by rwa [rHp1]))
    rw [hm, List.nil_append, m1, hd0_mem, rC1, writeWords_below _ _ _ (by omega)]

/-! ### Branchless `w`-level trie lookup (`tblLookupCode`) and `fig8SmRTSer` -/

@[expose] def tblLookupPre : List (RAMInstr numRegs) :=
  [.bin .add rD rX rONE, .load rT rD, .copy rN rWR]

@[expose] def tblTrieStep : List (RAMInstr numRegs) :=
  [.bin .sub rN rN rONE,
   .bin .shiftRight rD rSB rN,
   .bin .and rD rD rONE,
   .bin .add rD rT rD,
   .bin .div rI rT rT,
   .load rD rD,
   .bin .mul rT rD rI]

@[expose] def tblLookupFin : List (RAMInstr numRegs) :=
  [.bin .div rI rT rT,
   .bin .sub rI rONE rI,
   .bin .mul rI rX rI,
   .bin .add rI rI rT,
   .load rR rI]

/-- 17-instruction query-free trie lookup setting `rR := tblWord w mem rX rSB` in `9 * w + 9`
steps while preserving `mem` and all registers except `rD, rT, rN, rI, rR`. -/
@[expose] def tblLookupCode (o : Nat) : List (RAMInstr numRegs) :=
  tblLookupPre ++ (loopC (.eq rN rZ) (o + 3) (fun _ => tblTrieStep) ++ tblLookupFin)

theorem tblLookupCode_length (o : Nat) : (tblLookupCode o).length = 17 := rfl

theorem qfree_tblLookupCode (o : Nat) : QFree (tblLookupCode o) :=
  qfree_lit rfl

private theorem tblTrieStep_safe (w : Nat) (c : RAMCfg numRegs) (k p idx : Nat)
    (hN : c.data.regs rN = k + 1) (h1 : c.data.regs rONE = 1) (hT : c.data.regs rT = p)
    (hSB : c.data.regs rSB = idx) (hk : k < 2 ^ w) (hp1 : p + 1 < 2 ^ w) (hi : idx < 2 ^ w)
    (hw2 : 2 ≤ 2 ^ w) (hnf : c.data.mem (p + ((idx >>> k) &&& 1)) * (p / p) < 2 ^ w) :
    SafeAll w tblTrieStep c := by
  simp only [rN, rONE, rT, rSB] at hN h1 hT hSB
  rw [Nat.and_one_is_mod] at hnf
  have h2 := Nat.mod_lt (idx >>> k) (by decide : 2 > 0)
  have hpp := Nat.div_le_self p p
  simp [tblTrieStep, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    rN, rD, rSB, rONE, rT, rI, Fits, hN, h1, hT, hSB]
  exact ⟨hk, lt_of_le_of_lt (Nat.shiftRight_le _ _) hi, by omega, by omega, by omega, hnf⟩

private theorem tblLookupFin_safe (w : Nat) (c : RAMCfg numRegs) (x p : Nat)
    (h1 : c.data.regs rONE = 1) (hX : c.data.regs rX = x) (hT : c.data.regs rT = p)
    (hx : x + 1 < 2 ^ w) (hp : p + 1 < 2 ^ w) :
    SafeAll w tblLookupFin c := by
  simp only [rONE, rX, rT] at h1 hX hT
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp [tblLookupFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rI, rT, rONE, rX, rR, Fits, h1, hX, hT]
    exact ⟨by rintro rfl; simp at hx, by omega⟩
  · simp [tblLookupFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rI, rT, rONE, rX, rR, Fits, h1, hX, hT, Nat.div_self hp0]
    exact ⟨by rintro rfl; simp at hx, by omega⟩

private theorem loopTSum_const9 : ∀ K : Nat, loopTSum (fun _ => 7) K = 9 * K + 1
  | 0 => rfl
  | k + 1 => by simp only [loopTSum, loopTSum_const9 k]; omega

/-- Closed `DetB` specification for `tblLookupCode`. -/
theorem tblLookupCode_ok {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {o hb H : Nat}
    (hc : BlockAt p o (tblLookupCode o)) :
    ∃ g, DetB (spec := spec) w M p o 17
      (fun c =>
        c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB))
      g
      (fun c c' =>
        c'.data.mem = c.data.mem ∧
        c'.data.regs rR = tblWord w c.data.mem (c.data.regs rX) (c.data.regs rSB) ∧
        ∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → i ≠ rR → c'.data.regs i = c.data.regs i)
      (9 * w + 9) := by
  obtain ⟨hpre, hrest⟩ := blockAt_app hc (rfl : tblLookupPre.length = 3)
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest
    (rfl : (loopC (.eq rN rZ) (o + 3) (fun _ => tblTrieStep)).length = 9)
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  have hbLen : tblTrieStep.length = 7 := rfl
  rw [hbLen] at hbr hj
  have hw2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun mr c => (c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
      H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
      triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB)) ∧
      (c.data.mem, c.data.regs) = mr)
    _ (fun _ h => ⟨h, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  set x0 := r0 rX
  set idx := r0 rSB
  have hP := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    tblLookupPre o hpre) (rfl : _ = 3)).mono'
    (Pre' := fun c => (c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
      H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
      triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB)) ∧
      (c.data.mem, c.data.regs) = (m0, r0))
    (Q' := fun c c' => c' = execs tblLookupPre c) (t' := 3)
    (fun c ⟨⟨h1, _, _, hH1, hxH, _, _⟩, _⟩ => by
      have hf : Fits w (c.data.regs rX + 1) := by unfold Fits; omega
      simp [tblLookupPre, SafeAll, Safe, RAMBinOp.eval, h1, hf])
    (fun _ _ _ _ => rfl) le_rfl
  let Inv : Nat → RAMCfg numRegs → Prop := fun k d =>
    k ≤ w ∧ H + 1 < 2 ^ w ∧ x0 + 2 ≤ H ∧ idx < 2 ^ w ∧
    d.data.mem = m0 ∧ d.data.regs rN = k ∧
    trieFind m0 k (d.data.regs rT) idx = trieFind m0 w (m0 (x0 + 1)) idx ∧
    triePathBelow m0 hb H k (d.data.regs rT) idx ∧
    d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
    (∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → d.data.regs i = r0 i)
  have hBody : ∀ k, DetB (spec := spec) w M p (o + 3 + 1) 7
      (Inv (k + 1)) (execs tblTrieStep) (fun _ d' => Inv k d') 7 := by
    intro k
    exact (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      tblTrieStep (o + 3 + 1) hbody) hbLen).mono'
      (fun d ⟨hkw, hH1, hxH, hidx, hm, hNk, _, htp, h1, _, hfr⟩ => by
        have hk2 : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
        have htp' := triePathBelow_step m0 hb H k (d.data.regs rT) idx htp
        have hle0 := triePathBelow_le htp
        have hle1 := triePathBelow_le htp'
        have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
        rw [← hm] at hle1
        exact tblTrieStep_safe w d k (d.data.regs rT) idx hNk h1 rfl hSB hk2 (by omega) hidx hw2
          (by omega))
      (fun d _ ⟨hkw, hH1, hxH, hidx, hm, hNk, htf, htp, h1, hZ, hfr⟩ _ => by
        have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
        have htp' := triePathBelow_step m0 hb H k (d.data.regs rT) idx htp
        have htf' : trieFind m0 k (m0 (d.data.regs rT + ((idx >>> k) &&& 1)) *
            (d.data.regs rT / d.data.regs rT)) idx = trieFind m0 w (m0 (x0 + 1)) idx := by
          rw [← trieFind_step m0 k (d.data.regs rT) idx]; exact htf
        have heM : (execs tblTrieStep d).data.mem = m0 := by simpa [tblTrieStep, exec] using hm
        have heN : (execs tblTrieStep d).data.regs rN = k := by
          simp [tblTrieStep, exec, RAMData.set, RAMBinOp.eval, rN, rD, rI, rT, rONE, hNk, h1]
        have heT : (execs tblTrieStep d).data.regs rT =
            m0 (d.data.regs rT + ((idx >>> k) &&& 1)) * (d.data.regs rT / d.data.regs rT) := by
          simp [tblTrieStep, exec, RAMData.set, RAMBinOp.eval, rN, rD, rI, rT, rSB, rONE,
            hm, hNk, h1, hSB]
        refine ⟨by omega, hH1, hxH, hidx, heM, heN, heT ▸ htf', heT ▸ htp',
          by simpa [tblTrieStep, exec, rN, rD, rI, rT, rONE] using h1,
          by simpa [tblTrieStep, exec, rN, rD, rI, rT, rZ] using hZ,
          fun i i1 i2 i3 i4 => ?_⟩
        have heI : (execs tblTrieStep d).data.regs i = d.data.regs i := by
          simp [tblTrieStep, exec, i1, i2, i3, i4]
        exact heI.trans (hfr i i1 i2 i3 i4))
      le_rfl
  have hLoop := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 3) (lb := 7)
    (.eq rN rZ) Inv (gB := fun _ => execs tblTrieStep) (tB := fun _ => 7)
    hbr hj
    (fun _ _ _ h => h)
    (fun d _ ⟨_, _, _, _, _, hN0, _, _, _, hZ0, _⟩ => by simp [condHolds, hN0, hZ0])
    (fun _ d _ ⟨_, _, _, _, _, hNS, _, _, _, hZ0, _⟩ => by simp [condHolds, hNS, hZ0])
    hBody w
  have hF := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    tblLookupFin (o + 3 + 9) hfin) (rfl : _ = 5)).mono'
    (Pre' := Inv 0)
    (Q' := fun e e' => e' = execs tblLookupFin e) (t' := 5)
    (fun e ⟨_, hH1, hxH, _, _, _, _, htp, h1, _, hfr⟩ => by
      have hle := triePathBelow_le htp
      have hX : e.data.regs rX = x0 := hfr rX (by decide) (by decide) (by decide) (by decide)
      exact tblLookupFin_safe w e x0 (e.data.regs rT) h1 hX rfl (by omega) (by omega))
    (fun _ _ _ _ => rfl) le_rfl
  have hPL := det_seq hP hLoop (fun c _ ⟨⟨h1, hZ, hWR, hH1, hxH, hidx, htp⟩, hmr⟩ rfl => by
    have hm0 : c.data.mem = m0 := congrArg Prod.fst hmr
    have hr0 : c.data.regs = r0 := congrArg Prod.snd hmr
    subst hm0; subst hr0
    refine ⟨le_rfl, hH1, hxH, hidx, by simp [tblLookupPre, exec], ?_, ?_, ?_,
      by simpa [tblLookupPre, exec, rD, rT, rN, rONE] using h1,
      by simpa [tblLookupPre, exec, rD, rT, rN, rZ] using hZ,
      fun i i1 i2 i3 _ => by simp [tblLookupPre, exec, i1, i2, i3]⟩
    · simp [tblLookupPre, exec, RAMData.set, rD, rT, rN, rWR, hWR]
    · simp [tblLookupPre, exec, RAMData.set, RAMBinOp.eval, rD, rT, rN, rX, rONE, x0, h1]
    · simpa [tblLookupPre, exec, RAMData.set, RAMBinOp.eval, rD, rT, rN, rX, rONE, x0, h1]
        using htp)
  have hPLF := det_seq hPL hF (fun _ _ _ ⟨_, hInv0⟩ => hInv0)
  rw [loopTSum_const9 w] at hPLF
  refine ⟨_, (DetB.len_eq (len' := 17) hPLF (by omega)).mono' (fun _ h => h)
    (fun c _ ⟨_, hmr⟩ ⟨⟨rfl, _, _, _, _, hm, _, htf, _, h1, _, hfr⟩, rfl⟩ _ => ?_)
    (by omega)⟩
  have hm0 : c.data.mem = m0 := congrArg Prod.fst hmr
  have hr0 : c.data.regs = r0 := congrArg Prod.snd hmr
  subst hm0; subst hr0
  set e := loopGSum (o + 3) (o + 3 + 7 + 2) (fun _ => execs tblTrieStep) w (execs tblLookupPre c)
  have hX : e.data.regs rX = x0 := hfr rX (by decide) (by decide) (by decide) (by decide)
  have htw := tblWord_fin (w := w) htf
  refine ⟨by simpa [tblLookupFin, exec] using hm, ?_, fun i i1 i2 i3 i4 i5 => ?_⟩
  · rw [htw]
    simp [tblLookupFin, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rI, rT, rONE, rX, rR, hm, h1, hX]
  · have he : (execs tblLookupFin e).data.regs i = e.data.regs i := by
      simp [tblLookupFin, exec, i4, i5]
    exact he.trans (hfr i i1 i2 i3 i4)

/-! ### `fig8StTailSer`, `fig8StSer`, and `fig8SmRTSer` -/

@[expose, reducible] def fig8StRestT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt PtT) .nat)

@[expose, reducible] def fig8StTailT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))) (fig8StRestT ℓ Pt)

@[expose] def fig8TailSetup : List (RAMInstr numRegs) :=
  [.load rN rX,
   .bin .add rT rX rONE,
   .load rSB rT,
   .bin .add rT rSB rONE,
   .load rT rT,
   .bin .add rT rT rONE,
   .load rI rT,
   .bin .add rI rI rONE,
   .store regHp rSB,
   .bin .add rD regHp rONE,
   .store rD rN,
   .bin .add rD rD rONE,
   .store rD rZ,
   .bin .add rD rD rONE,
   .store rD rI]

theorem fig8TailSetup_length : fig8TailSetup.length = 15 := rfl

@[expose] def fig8TblLoadIdx : List (RAMInstr numRegs) :=
  [.bin .add rD regHp rONE,
   .load rX rD,
   .bin .add rD rD rONE,
   .load rSB rD]

@[expose] def fig8TblStepPost : List (RAMInstr numRegs) :=
  [.bin .add rD regHp rONE,
   .bin .add rD rD rONE,
   .load rT rD,
   .bin .add rT rT rONE,
   .store rD rT,
   .bin .add rD rD rONE,
   .load rI rD,
   .bin .sub rI rI rONE,
   .store rD rI]

@[expose] def tblPrefixStep {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {u : Ty S} (Sopt : TSerI w enc regQ u []) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConst regQ true o' ++
    (fig8TblLoadIdx ++
      (tblLookupCode (o' + 16) ++
        (Sopt.code (o' + 33) ++ fig8TblStepPost)))

theorem tblPrefixStep_length {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {u : Ty S} (Sopt : TSerI w enc regQ u []) (o' : Nat) :
    (tblPrefixStep Sopt o').length = 42 + Sopt.len := by
  simp [tblPrefixStep, fig8TblLoadIdx, fig8TblStepPost, wrConst_length, tblLookupCode_length,
    Sopt.code_length]
  omega


private theorem encodeListBits_length_gt {α : Type} (f : α → List Bool) :
    ∀ l : List α, l.length < (encodeListBits f l).length
  | [] => by simp [encodeListBits]
  | _ :: xs => by
      have ih := encodeListBits_length_gt f xs
      simp only [encodeListBits, List.length_cons, List.length_append]
      omega

@[expose] def tblEntryTimeSum {α : Type} (w : Nat) (ft : α → Nat) : List α → Nat
  | [] => 16
  | a :: l => ((9 * w + 38 + ft a) + 2) + tblEntryTimeSum w ft l

private theorem encodeListBits_le_tblEntryTime {α : Type} (w : Nat) {f : α → List Bool}
    {ft : α → Nat} (h : ∀ a, (f a).length ≤ ft a) :
    ∀ l : List α, (encodeListBits f l).length ≤ tblEntryTimeSum w ft l
  | [] => by simp [encodeListBits, tblEntryTimeSum]
  | a :: l => by
      have ha := h a
      have ih := encodeListBits_le_tblEntryTime w h l
      simp only [encodeListBits, tblEntryTimeSum, List.length_cons, List.length_append]
      omega

private theorem tblEntryTimeSum_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    ∀ l : List (Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote),
      tblEntryTimeSum w (optRecvSer (ℓ := ℓ) (Pt := Pt) w).time l ≤
        (9 * w + 139) * (encodeListBits (optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits l).length
  | [] => by
      simp only [tblEntryTimeSum, encodeListBits, List.length_singleton, Nat.mul_one]
      omega
  | o :: l => by
      have ho := optRecvSer_time_le (ℓ := ℓ) (Pt := Pt) w o
      have ih := tblEntryTimeSum_le w l
      set M := 9 * w + 139
      have h87 : 87 * ((optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits o).length ≤
          M * ((optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits o).length :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [tblEntryTimeSum, encodeListBits, List.length_cons, List.length_append]
      calc ((9 * w + 38 + (optRecvSer (ℓ := ℓ) (Pt := Pt) w).time o) + 2) +
            tblEntryTimeSum w (optRecvSer (ℓ := ℓ) (Pt := Pt) w).time l
          ≤ M * 1 + M * ((optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits o).length +
              M * (encodeListBits (optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits l).length := by omega
        _ = M * (((optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits o).length +
              (encodeListBits (optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits l).length + 1) := by ring

/-- Generic `TSer4` serializer for `.prod (.tbl u) (.prod tA (.prod tB .nat))`, emitting the
prefix list `(List.range (tc + 1)).map vrTbl` via `Sopt : TSerI w enc regQ u []` followed by
`Srest : NSerI w enc regQ (.prod tA (.prod tB .nat)) []`, using `[H, H + 4)` for
`[restPtr, x_tbl, idx, rem]`. -/
@[expose] def tser4TblPrefixRest {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {u tA tB : Ty S} (Sopt : TSerI w enc regQ u [])
    (Srest : NSerI w enc regQ (.prod tA (.prod tB .nat)) []) (π : List Bool) :
    TSer4 w enc regQ (.prod (.tbl u) (.prod tA (.prod tB .nat))) π where
  code o :=
    let oL := o + (navCode π).length + 15
    let lb := 42 + Sopt.len
    let oF := oL + (lb + 2)
    navCode π ++
      (fig8TailSetup ++
        (loopC (.eq rI rZ) oL (tblPrefixStep Sopt) ++
          (wrConst regQ false oF ++ ([.load rR regHp] ++ Srest.code (oF + 13)))))
  len :=
    (navCode π).length + (15 + (((42 + Sopt.len) + 2) + (12 + (1 + Srest.len))))
  code_length _ := by
    simp [fig8TailSetup_length, loopC_length, tblPrefixStep_length, wrConst_length,
      Srest.code_length]
    omega
  qfree _ :=
    (qfree_navCode π).append ((qfree_lit rfl).append
      ((QFree.cons rfl (((qfree_wrConst regQ true _).append
        ((qfree_lit rfl).append ((qfree_tblLookupCode _).append
          ((Sopt.qfree _).append (qfree_lit rfl))))).append
        (qfree_lit rfl))).append
      ((qfree_wrConst regQ false _).append
        (QFree.cons rfl (Srest.qfree _)))))
  bits v :=
    encodeListBits Sopt.bits ((List.range (v.2.2.2 + 1)).map v.1) ++ Srest.bits v.2
  time v :=
    (navCode π).length + 17 +
      tblEntryTimeSum w Sopt.time ((List.range (v.2.2.2 + 1)).map v.1) +
      Srest.time v.2
  bits_le_time v := by
    have h1 := encodeListBits_le_tblEntryTime w Sopt.bits_le_time
      ((List.range (v.2.2.2 + 1)).map v.1)
    have h2 := Srest.bits_le_time v.2
    simp only [List.length_append]
    omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    rcases v with ⟨vrTbl, γv, cur?, (tc : Nat)⟩
    let l := (List.range (tc + 1)).map vrTbl
    let lb := 42 + Sopt.len
    set oL := o + (navCode π).length + 15
    set oF := oL + (lb + 2)
    obtain ⟨hnav, hr0⟩ := blockAt_app hc rfl
    obtain ⟨hsetup, hr1⟩ := blockAt_app hr0 fig8TailSetup_length
    have hloopLen : (loopC (.eq rI rZ) oL (tblPrefixStep Sopt)).length = lb + 2 := by
      simp [loopC_length, tblPrefixStep_length, lb]
    obtain ⟨hloop, hr2⟩ := blockAt_app hr1 hloopLen
    have hloop' : BlockAt p oL (loopC (.eq rI rZ) oL (tblPrefixStep Sopt)) := hloop
    have hr2' : BlockAt p oF
        (wrConst regQ false oF ++ ([.load rR regHp] ++ Srest.code (oF + 13))) := hr2
    obtain ⟨hnil, hr3⟩ := blockAt_app hr2' (wrConst_length regQ false oF)
    obtain ⟨hloadR, hSrest⟩ := blockAt_app hr3 (rfl : ([RAMInstr.load rR regHp]).length = 1)
    have hSrest' : BlockAt p (oF + 13) (Srest.code (oF + 13)) := hSrest
    obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop'
    have hbodyLen : (tblPrefixStep Sopt (oL + 1)).length = lb :=
      tblPrefixStep_length Sopt (oL + 1)
    rw [hbodyLen] at hbr hj
    obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
    obtain ⟨hb2, hbr2⟩ := blockAt_app hbr1 (rfl : fig8TblLoadIdx.length = 4)
    rw [show oL + 1 + 12 + 4 = (oL + 1) + 16 by omega] at hbr2
    obtain ⟨hb3, hbr3⟩ := blockAt_app hbr2 (tblLookupCode_length ((oL + 1) + 16))
    rw [show (oL + 1) + 16 + 17 = (oL + 1) + 33 by omega] at hbr3
    obtain ⟨hb4, hb5⟩ := blockAt_app hbr3 (Sopt.code_length ((oL + 1) + 33))
    -- 1. Setup block (`15` instructions)
    let totalBits := encodeListBits Sopt.bits l ++ Srest.bits (γv, (cur?, tc))
    have htc1Lt : tc + 1 < totalBits.length := by
      have hgt : l.length < (encodeListBits Sopt.bits l).length :=
        encodeListBits_length_gt Sopt.bits l
      have hlenL : l.length = tc + 1 := by simp [l]
      have htot : totalBits.length =
          (encodeListBits Sopt.bits l).length + (Srest.bits (γv, (cur?, tc))).length :=
        List.length_append
      omega
    have hSetupB := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      fig8TailSetup (o + (navCode π).length) hsetup) fig8TailSetup_length).mono'
      (Pre' := fun c => NSerPre4 w enc regQ hb H R (.prod (.tbl u) (.prod tA (.prod tB .nat)))
          (vrTbl, (γv, (cur?, tc))) π acc totalBits.length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun c c' => c' = execs fig8TailSetup c) (t' := 15)
      (fun c ⟨hc', hX⟩ => by
        obtain ⟨_, _, hxH, _, _, _, hprH, _, _, _, hpctH, _, htcEq0, _⟩ := hc'.base.repr
        have hH4 : H + 4 ≤ c.data.regs rC := hc'.hp4LeC
        have hfAll : Fits w (c.data.regs rC + acc.length + totalBits.length) := hc'.base.wrPre.fit
        have hfH3 : Fits w (H + 3) := fits_mono (by omega) hfAll
        have hfH2 : Fits w (H + 2) := fits_mono (by omega) hfH3
        have hfH1 : Fits w (H + 1) := fits_mono (by omega) hfH2
        have hfx1 : Fits w (c.data.regs rX + 1) := fits_mono (by rw [hX]; omega) hfH1
        have hfpr1 : Fits w (c.data.mem (c.data.regs rX + 1) + 1) :=
          fits_mono (by rw [hX]; omega) hfH1
        have hfpct1 : Fits w (c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 1) :=
          fits_mono (by rw [hX]; omega) hfH1
        have htcEq : c.data.mem (c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 1) = tc := by
          rw [hX]; exact htcEq0
        have hftc1 : Fits w (tc + 1) :=
          fits_mono (by have := htc1Lt; omega) hfAll
        simp only [rX] at hfx1 hfpr1 hfpct1 htcEq
        rw [← hc'.hpEq] at hfH1 hfH2 hfH3
        simp only [regHp] at hfH1 hfH2 hfH3
        simp [fig8TailSetup, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
          regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hc'.base.wrPre.one, hc'.base.wrPre.zero,
          hfH1, hfH2, hfH3, hfx1, hfpr1, hfpct1, htcEq, hftc1])
      (fun _ _ _ _ => rfl) le_rfl
    -- 2. Parameterized loop + nil + Srest
    have hRest : ∃ gRest, DetB (spec := spec) w M p oL (((lb + 2) + 12) + 1 + Srest.len)
        (fun d => ∃ x_tbl p_rest : Nat,
          WrPre w regQ acc totalBits.length d ∧
          d.data.regs regHp = H ∧
          H + 4 ≤ d.data.regs rC ∧
          d.data.mem H = p_rest ∧
          d.data.mem (H + 1) = x_tbl ∧
          d.data.mem (H + 2) = 0 ∧
          d.data.mem (H + 3) = tc + 1 ∧
          d.data.regs rI = tc + 1 ∧
          Repr w enc hb H d.data.mem (.tbl u) vrTbl x_tbl ∧
          Repr w enc hb H d.data.mem (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest)
        gRest
        (TWrPost4 w H regQ acc totalBits)
        (2 + tblEntryTimeSum w Sopt.time l + Srest.time (γv, (cur?, tc))) := by
      refine det_param _ (fun d => (d.data.mem, d.data.regs))
        (fun mr d => (∃ x_tbl p_rest : Nat,
          WrPre w regQ acc totalBits.length d ∧
          d.data.regs regHp = H ∧
          H + 4 ≤ d.data.regs rC ∧
          d.data.mem H = p_rest ∧
          d.data.mem (H + 1) = x_tbl ∧
          d.data.mem (H + 2) = 0 ∧
          d.data.mem (H + 3) = tc + 1 ∧
          d.data.regs rI = tc + 1 ∧
          Repr w enc hb H d.data.mem (.tbl u) vrTbl x_tbl ∧
          Repr w enc hb H d.data.mem (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest) ∧
          (d.data.mem, d.data.regs) = mr)
        _ (fun _ h => ⟨h, rfl⟩) ?_
      rintro ⟨m0, r0⟩
      by_cases hw0 : 0 < w
      · let preBits : Nat → List Bool := fun k =>
          (l.take (l.length - k)).flatMap (fun x => true :: Sopt.bits x)
        let remBits : Nat → List Bool := fun k =>
          encodeListBits Sopt.bits (l.drop (l.length - k)) ++ Srest.bits (γv, (cur?, tc))
        have hSplitBits : ∀ k, k ≤ l.length → preBits k ++ remBits k = totalBits := by
          intro k _
          have htd : l.take (l.length - k) ++ l.drop (l.length - k) = l := List.take_append_drop _ _
          dsimp only [preBits, remBits, totalBits]
          rw [← List.append_assoc]
          congr 1
          conv_rhs => rw [← htd]
          clear htd
          induction (l.take (l.length - k)) with
          | nil => rfl
          | cons x xs ih =>
              simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]
              rw [ih]
        let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
          ∃ x_tbl p_rest : Nat,
            k ≤ l.length ∧
            WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧
            r0 regHp = H ∧
            H + 4 ≤ r0 rC ∧
            (∀ a, (a < H ∨ r0 rC ≤ a) →
              c.data.mem a = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) a) ∧
            c.data.mem H = p_rest ∧
            c.data.mem (H + 1) = x_tbl ∧
            c.data.mem (H + 2) = l.length - k ∧
            c.data.mem (H + 3) = k ∧
            c.data.regs rI = k ∧
            (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
              c.data.regs i = r0 i) ∧
            Repr w enc hb H m0 (.tbl u) vrTbl x_tbl ∧
            Repr w enc hb H m0 (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest
        let tBk : Nat → Nat := fun k =>
          if hk : k + 1 ≤ l.length then
            9 * w + 38 + Sopt.time (l.get ⟨l.length - (k + 1), by omega⟩)
          else 9 * w + 38
        have hBodyAll : ∀ k, ∃ gBk,
            DetB (spec := spec) w M p (oL + 1) lb
              (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) := by
          intro k
          by_cases hkLe : k + 1 ≤ l.length
          · have hk : l.length - (k + 1) < l.length := by omega
            let idx := l.length - (k + 1)
            let elem := l.get ⟨idx, hk⟩
            let accK := acc ++ preBits (k + 1)
            have helemEq : elem = vrTbl idx := by
              dsimp only [elem, l]
              simp
            have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
              have h1l : l.length - k = (l.length - (k + 1)) + 1 := by omega
              rw [h1l, ← List.cons_getElem_drop_succ (h := hk)]
              rfl
            obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true
              accK (oL + 1) regQ_ge13 hb1
            have h1' := (DetB.len_eq h1 (wrConst_length regQ true (oL + 1))).mono'
              (Pre' := Inv (k + 1))
              (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1)
              (fun c ⟨_, _, _, hW, _⟩ => wrPre_mono hW (by
                dsimp only [remBits]
                rw [hremDrop]
                simp [encodeListBits]))
              (fun _ _ hcI hq => ⟨hcI, hq⟩) le_rfl
            have h2 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
              fig8TblLoadIdx (oL + 1 + 12) hb2) (rfl : _ = 4)).mono'
              (Pre' := fun c1 => c1.data.regs regHp = H ∧ c1.data.regs rONE = 1 ∧ Fits w (H + 2))
              (Q' := fun c1 c2 => c2 = execs fig8TblLoadIdx c1) (t' := 4)
              (fun c1 ⟨hhp, h1o, hfH2⟩ => by
                have hfH1 : Fits w (H + 1) := fits_mono (by omega) hfH2
                rw [← hhp] at hfH1 hfH2
                simp only [regHp] at hfH1 hfH2
                simp [fig8TblLoadIdx, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rX, rSB, rONE, h1o, hfH1, hfH2])
              (fun _ _ _ _ => rfl) le_rfl
            obtain ⟨g3, h3⟩ := tblLookupCode_ok (spec := spec) hw0 (M := M) (p := p)
              (hb := hb) (H := H) hb3
            obtain ⟨g4, h4⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
              (o := (oL + 1) + 33) (len := Sopt.len) (t := Sopt.time elem)
              (fun c3 => NSerPre w enc regQ hb H (c3.data.regs rR) u elem []
                (accK ++ [true]) (Sopt.bits elem).length c3)
              (fun c3 => c3.data.regs rR)
              (fun Rcur c3 => NSerPre w enc regQ hb H Rcur u elem []
                (accK ++ [true]) (Sopt.bits elem).length c3 ∧ c3.data.regs rR = Rcur)
              (TWrPost w regQ (accK ++ [true]) (Sopt.bits elem))
              (fun _ h => ⟨h, rfl⟩)
              (fun Rcur => by
                obtain ⟨gO, hO⟩ := Sopt.ok (spec := spec) M p ((oL + 1) + 33) hb H Rcur elem
                  (accK ++ [true]) hb4
                exact ⟨gO, hO.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩)
            have h5 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
              fig8TblStepPost (((oL + 1) + 33) + Sopt.len) hb5) (rfl : _ = 9)).mono'
              (Pre' := fun c4 => c4.data.regs regHp = H ∧ c4.data.regs rONE = 1 ∧
                Fits w (H + 3) ∧ c4.data.mem (H + 2) = idx ∧ Fits w (idx + 1) ∧
                c4.data.mem (H + 3) = k + 1 ∧ Fits w k)
              (Q' := fun c4 c5 => c5 = execs fig8TblStepPost c4) (t' := 9)
              (fun c4 ⟨hhp, h1o, hfH3, hm2, hfidx, hm3, hfk⟩ => by
                have hfH2 : Fits w (H + 2) := fits_mono (by omega) hfH3
                have hfH1 : Fits w (H + 1) := fits_mono (by omega) hfH2
                rw [← hhp] at hfH1 hfH2 hfH3 hm2 hm3
                simp only [regHp] at hfH1 hfH2 hfH3 hm2 hm3
                simp [fig8TblStepPost, SafeAll, Safe, exec, RAMData.set, Function.update,
                  RAMBinOp.eval, regHp, rD, rT, rI, rONE, h1o, hfH1, hfH2, hfH3, hm2, hfidx,
                  hm3, hfk])
              (fun _ _ _ _ => rfl) le_rfl
            have hremLen : (remBits (k + 1)).length =
                1 + (Sopt.bits elem).length + (remBits k).length := by
              dsimp only [remBits]
              rw [hremDrop, encodeListBits, List.cons_append, List.length_cons, List.append_assoc,
                List.length_append, List.length_append]
              omega
            have hpreStep : preBits k = preBits (k + 1) ++ (true :: Sopt.bits elem) := by
              dsimp only [preBits]
              have h1l : l.length - k = idx + 1 := by omega
              rw [h1l, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
                List.flatMap_append, List.flatMap_singleton]
              rfl
            have h12 := det_seq h1' h2 (fun c _ _ ⟨⟨_, _, _, hW, hHp0, hHC, _, _, _, _, _, _, hfr,
                _, _⟩, hq1⟩ => by
              set c1 := g1 c
              have hhp1 : c1.data.regs regHp = H := by
                rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
              have hrC0 : c.data.regs rC = r0 rC :=
                hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
              have hr1_1 : c1.data.regs rONE = 1 :=
                (hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.one
              exact ⟨hhp1, hr1_1, fits_mono (by omega) hW.fit⟩)
            have h123 := det_seq (DetB.len_eq (len' := 16) h12 rfl) h3
              (fun c _ _ ⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, hmA,
                hmH0, hmH1, hmH2, hmH3, _, hfr, hRtbl, _⟩, hq1⟩, rfl⟩ => by
              set c1 := g1 c
              set c2 := execs fig8TblLoadIdx c1
              have hrC0 : c.data.regs rC = r0 rC :=
                hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
              have hhp1 : c1.data.regs regHp = H := by
                rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
              have hm1_H1 : c1.data.mem (H + 1) = x_tbl := by
                rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH1]
              have hm1_H2 : c1.data.mem (H + 2) = idx := by
                rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
              have hag2 : AgreeOn hb H m0 c2.data.mem := fun a _ ha => by
                have hc2m : c2.data.mem = c1.data.mem := rfl
                rw [hc2m, hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmA a (Or.inl ha),
                  writeWords_below _ _ _ (by omega)]
              have hRtbl2 := Repr_stable w enc hag2 (.tbl u) vrTbl x_tbl hRtbl
              have hr1_1 : c1.data.regs rONE = 1 :=
                (hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.one
              have hrZ_1 : c1.data.regs rZ = 0 :=
                (hq1.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.zero
              have hrWR_1 : c1.data.regs rWR = w :=
                (hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.wr
              have hH1lt : H + 1 < 2 ^ w := fits_mono (by omega) hW.fit
              have hidxLt : idx < 2 ^ w := by
                have hfitAll := hW.fit
                have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                    acc.length + totalBits.length := by
                  rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe,
                    List.length_append]
                have hlEq : l.length = tc + 1 := by simp [l]
                dsimp only [idx]
                exact fits_mono (by omega) hfitAll
              have hc2X : c2.data.regs rX = x_tbl := by
                have hhp1' := hhp1
                have hr1' := hr1_1
                simp only [regHp, rONE] at hhp1' hr1'
                simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H1]
              have hc2SB : c2.data.regs rSB = idx := by
                have hhp1' := hhp1
                have hr1' := hr1_1
                simp only [regHp, rONE] at hhp1' hr1'
                simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H2]
              refine ⟨by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using hr1_1,
                by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using hrZ_1,
                by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using hrWR_1,
                hH1lt, by rw [hc2X]; exact hRtbl2.2.2.1, by rw [hc2SB]; exact hidxLt, ?_⟩
              rw [hc2X, hc2SB]
              exact (hRtbl2.2.2.2 idx hidxLt).1)
            have h1234 := det_seq (DetB.len_eq (len' := 33) h123 rfl) h4
              (fun c _ _ ⟨⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, hmA,
                hmH0, hmH1, hmH2, hmH3, _, hfr, hRtbl, _⟩, hq1⟩, rfl⟩, hq3⟩ => by
              set c1 := g1 c
              set c2 := execs fig8TblLoadIdx c1
              set c3 := g3 c2
              have hW1 : WrPre w regQ (accK ++ [true]) ((Sopt.bits elem).length + (remBits k).length) c1 :=
                wrPre_after_post regQ_ge13
                  (show WrPre w regQ accK (([true]).length + ((Sopt.bits elem).length + (remBits k).length)) c by
                    simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
              have hrC0 : c.data.regs rC = r0 rC :=
                hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
              have hhp1 : c1.data.regs regHp = H := by
                rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
              have hrC1 : c1.data.regs rC = r0 rC :=
                (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hrC0
              have hm1_H1 : c1.data.mem (H + 1) = x_tbl := by
                rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH1]
              have hm1_H2 : c1.data.mem (H + 2) = idx := by
                rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
              have hc2X : c2.data.regs rX = x_tbl := by
                have hhp1' := hhp1
                have hr1' := hW1.one
                simp only [regHp, rONE] at hhp1' hr1'
                simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H1]
              have hc2SB : c2.data.regs rSB = idx := by
                have hhp1' := hhp1
                have hr1' := hW1.one
                simp only [regHp, rONE] at hhp1' hr1'
                simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H2]
              have hhp3 : c3.data.regs regHp = H :=
                (hq3.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regHp] using hhp1)
              have hrC3 : c3.data.regs rC = r0 rC :=
                (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
              have hm3 : c3.data.mem = c1.data.mem := hq3.1
              have hag3 : AgreeOn hb H m0 c3.data.mem := fun a _ ha => by
                rw [hm3, hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmA a (Or.inl ha),
                  writeWords_below _ _ _ (by omega)]
              have hRtbl3 := Repr_stable w enc hag3 (.tbl u) vrTbl x_tbl hRtbl
              have hidxLt : idx < 2 ^ w := by
                have hfitAll := hW.fit
                have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                    acc.length + totalBits.length := by
                  rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe,
                    List.length_append]
                have hlEq : l.length = tc + 1 := by simp [l]
                dsimp only [idx]
                exact fits_mono (by omega) hfitAll
              have hrR3 : c3.data.regs rR = tblWord w c3.data.mem x_tbl idx := by
                rw [hq3.2.1, hc2X, hc2SB]
                have hc2m : c2.data.mem = c1.data.mem := rfl
                rw [hc2m, hm3]
              refine ⟨⟨hw0,
                (hq3.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using hW1.one),
                (hq3.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using hW1.zero),
                (hq3.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using hW1.wr),
                by rw [hm3, hrC3, ← hrC1]; exact hW1.words,
                (hq3.2.2 regQ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regQ] using hW1.len),
                by rw [hrC3, ← hrC1]; exact fits_mono (by omega) hW1.fit⟩,
                rfl, by rw [hrC3]; omega, trivial, ?_⟩
              simp only [navFrom, hrR3, helemEq]
              exact (hRtbl3.2.2.2 idx hidxLt).2)
            have h5' : DetB (spec := spec) w M p ((oL + 1) + (33 + Sopt.len)) 9
                (fun c4 => c4.data.regs regHp = H ∧ c4.data.regs rONE = 1 ∧
                  Fits w (H + 3) ∧ c4.data.mem (H + 2) = idx ∧ Fits w (idx + 1) ∧
                  c4.data.mem (H + 3) = k + 1 ∧ Fits w k)
                (execs fig8TblStepPost)
                (fun c4 c5 => c5 = execs fig8TblStepPost c4) 9 := by
              simpa only [Nat.add_assoc] using h5
            have h12345 := det_seq h1234 h5' (fun c _ _ ⟨⟨⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, _,
                _, _, hmH2, hmH3, _, hfr, _, _⟩, hq1⟩, rfl⟩, hq3⟩, hq4⟩ => by
              set c1 := g1 c
              set c2 := execs fig8TblLoadIdx c1
              set c3 := g3 c2
              set c4 := g4 c3
              have hrC0 : c.data.regs rC = r0 rC :=
                hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)
              have hhp1 : c1.data.regs regHp = H := by
                rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
              have hrC1 : c1.data.regs rC = r0 rC :=
                (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hrC0
              have hrC3 : c3.data.regs rC = r0 rC :=
                (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
              have hhp4 : c4.data.regs regHp = H :=
                (hq4.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)).trans
                  ((hq3.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                    (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regHp] using hhp1))
              have hr1_4 : c4.data.regs rONE = 1 :=
                (hq4.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)).trans
                  ((hq3.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                    (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using
                      ((hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide)).trans hW.one)))
              have hm4_H2 : c4.data.mem (H + 2) = idx := by
                rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
                change c1.data.mem (H + 2) = idx
                rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
              have hm4_H3 : c4.data.mem (H + 3) = k + 1 := by
                rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
                change c1.data.mem (H + 3) = k + 1
                rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH3]
              have hfitAll := hW.fit
              have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                  acc.length + totalBits.length := by
                rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe,
                  List.length_append]
              have hlEq : l.length = tc + 1 := by simp [l]
              exact ⟨hhp4, hr1_4, fits_mono (by omega) hfitAll, hm4_H2,
                fits_mono (by dsimp only [idx]; omega) hfitAll, hm4_H3,
                fits_mono (by omega) hfitAll⟩)
            refine ⟨_, (DetB.len_eq (len' := lb) h12345 (by dsimp only [lb]; omega)).mono'
              (fun _ h => h)
              (fun c _ _ ⟨⟨⟨⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, hmA, hmH0, hmH1, hmH2, hmH3, _,
                  hfr, hRtbl, hRrest⟩, hq1⟩, rfl⟩, hq3⟩, hq4⟩, rfl⟩ => ?_)
              (by dsimp only [tBk, elem, idx]; simp only [hkLe, ↓reduceDIte]; omega)⟩
            set c1 := g1 c
            set c2 := execs fig8TblLoadIdx c1
            set c3 := g3 c2
            set c4 := g4 c3
            set c5 := execs fig8TblStepPost c4
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hhp1 : c1.data.regs regHp = H := by
              rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
            have hrC1 : c1.data.regs rC = r0 rC :=
              (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hrC0
            have hrC3 : c3.data.regs rC = r0 rC :=
              (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
            have hrC4 : c4.data.regs rC = r0 rC :=
              (hq4.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans hrC3
            have hhp4 : c4.data.regs regHp = H :=
              (hq4.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans
                ((hq3.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regHp] using hhp1))
            have hr1_4 : c4.data.regs rONE = 1 :=
              (hq4.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans
                ((hq3.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using
                    ((hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide)).trans hW.one)))
            have hrZ_4 : c4.data.regs rZ = 0 :=
              (hq4.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans
                ((hq3.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using
                    ((hq1.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide)).trans hW.zero)))
            have hrWR_4 : c4.data.regs rWR = w :=
              (hq4.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans
                ((hq3.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using
                    ((hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide)).trans hW.wr)))
            have hm4_out : ∀ a, (a < H ∨ r0 rC ≤ a) →
                c4.data.mem a = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) a := by
              intro a ha
              rw [hq4.2.1, hrC3, hq3.1]
              change writeWords c1.data.mem (r0 rC) (packBits w ((accK ++ [true]) ++ Sopt.bits elem)) a = _
              have heqB : (accK ++ [true]) ++ Sopt.bits elem = acc ++ preBits k := by
                simp [accK, hpreStep, List.append_assoc]
              rw [heqB]
              rcases ha with haH | haC
              · rw [writeWords_below _ _ _ (by omega), hq1.2.1, hrC0,
                  writeWords_below _ _ _ (by omega), hmA a (Or.inl haH),
                  writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
              · have hle0 : (packBits w (acc ++ preBits (k + 1))).length ≤
                    (packBits w (acc ++ preBits k)).length := by
                  rw [← heqB]
                  exact packBits_length_mono hw0 (by simp [accK, List.append_assoc])
                have hle1 : (packBits w (accK ++ [true])).length ≤
                    (packBits w (acc ++ preBits k)).length := by
                  rw [← heqB]
                  exact packBits_length_mono hw0 (by simp)
                by_cases hin : a < r0 rC + (packBits w (acc ++ preBits k)).length
                · have hi : a - r0 rC < (packBits w (acc ++ preBits k)).length := by omega
                  have heqA : r0 rC + (a - r0 rC) = a := by omega
                  rw [← heqA, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
                · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hq1.2.1, hrC0,
                    writeWords_out _ _ _ _ (Or.inr (by omega)), hmA a (Or.inr haC),
                    writeWords_out _ _ _ _ (Or.inr (by omega)),
                    writeWords_out _ _ _ _ (Or.inr (by omega))]
            have hm4_H0 : c4.data.mem H = p_rest := by
              rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
              change c1.data.mem H = p_rest
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH0]
            have hm4_H1 : c4.data.mem (H + 1) = x_tbl := by
              rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
              change c1.data.mem (H + 1) = x_tbl
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH1]
            have hm4_H2 : c4.data.mem (H + 2) = idx := by
              rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
              change c1.data.mem (H + 2) = idx
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
            have hm4_H3 : c4.data.mem (H + 3) = k + 1 := by
              rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
              change c1.data.mem (H + 3) = k + 1
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH3]
            have hhp4' := hhp4; simp only [regHp] at hhp4'
            have hr1_4' := hr1_4; simp only [rONE] at hr1_4'
            have hm5_eq : ∀ a, a ≠ H + 2 → a ≠ H + 3 → c5.data.mem a = c4.data.mem a := by
              intro a ha2 ha3
              simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
                regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc,
                Function.update_of_ne ha2, Function.update_of_ne ha3]
            have hc5_words : WordsAt c5.data.mem (r0 rC) (packBits w (acc ++ preBits k)) := by
              intro j hj
              rw [hm5_eq (r0 rC + j) (by omega) (by omega),
                hm4_out (r0 rC + j) (Or.inr (Nat.le_add_right _ _)),
                writeWords_in _ _ _ _ hj]
            have hc5_len : c5.data.regs regQ = (acc ++ preBits k).length := by
              have h5q : c5.data.regs regQ = c4.data.regs regQ := by
                simp [c5, fig8TblStepPost, exec, rD, rT, rI, regQ]
              rw [h5q, hq4.1]
              simp [accK, hpreStep, List.append_assoc]
            have hc5_rC : c5.data.regs rC = r0 rC := by
              have h5c : c5.data.regs rC = c4.data.regs rC := by
                simp [c5, fig8TblStepPost, exec, rD, rT, rI, rC]
              exact h5c.trans hrC4
            have heqFit : c5.data.regs rC + (acc ++ preBits k).length + (remBits k).length =
                c.data.regs rC + (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length := by
              simp only [hc5_rC, hrC0, Nat.add_assoc, ← List.length_append, List.append_assoc,
                hSplitBits k (by omega), hSplitBits (k + 1) hkLe]
            refine ⟨x_tbl, p_rest, by omega,
              ⟨hw0,
               by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rONE] using hr1_4,
               by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rZ] using hrZ_4,
               by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rWR] using hrWR_4,
               by rwa [hc5_rC],
               hc5_len,
               by rw [heqFit]; exact hW.fit⟩,
              hHp0, hHC,
              fun a ha => by
                rw [hm5_eq a (by omega) (by omega)]
                exact hm4_out a ha,
              by rw [hm5_eq H (by omega) (by omega), hm4_H0],
              by rw [hm5_eq (H + 1) (by omega) (by omega), hm4_H1],
              by
                have h1l : l.length - k = idx + 1 := by omega
                rw [h1l]
                simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, hm4_H2],
              by
                simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, hm4_H3],
              by
                simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
                  regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, hm4_H3],
              fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
                have he5 : c5.data.regs i = c4.data.regs i := by
                  simp [c5, fig8TblStepPost, exec, i2, i3, i4]
                have he2 : c2.data.regs i = c1.data.regs i := by
                  simp [c2, fig8TblLoadIdx, exec, i1, i4, i6]
                rw [he5, hq4.2.2 i i1 i2 i3 i4 i5 i6 i7 i8, hq3.2.2 i i4 i2 i5 i3 i7,
                  he2, hq1.2.2 i i1 i2 i3 i4 i5 i6 i8, hfr i i1 i2 i3 i4 i5 i6 i7 i8],
              hRtbl, hRrest⟩
          · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p)
              (oL + 1) lb (tBk k) id (fun _ _ => False)).mono'
              (fun _ ⟨_, _, hkLe', _⟩ => absurd hkLe' hkLe) (fun _ _ _ h => h.elim) le_rfl⟩
        choose gBk hgBk using hBodyAll
        have hLoop := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := oL) (lb := lb)
          (.eq rI rZ) Inv (gB := gBk) (tB := tBk)
          hbr hj
          (fun k c pc' ⟨x_tbl, p_rest, hk, hW, hHp0, hHC, hm, hm0', hm1', hm2', hm3', hI, hfr,
              hRt, hRr⟩ =>
            ⟨x_tbl, p_rest, hk, wrPre_goto pc' hW, hHp0, hHC, hm, hm0', hm1', hm2', hm3', hI,
              hfr, hRt, hRr⟩)
          (fun c _ ⟨_, _, _, hW, _, _, _, _, _, _, _, hI0, _⟩ => by simp [condHolds, hI0, hW.zero])
          (fun k c _ ⟨_, _, _, hW, _, _, _, _, _, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero])
          hgBk l.length
        -- Nil terminator `false` + `.load rR regHp` + `Srest`
        let accEnd := acc ++ preBits 0
        obtain ⟨gNil, hNil⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false
          accEnd oF regQ_ge13 hnil
        rw [wrConst_length] at hNil
        have hLoadR := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
          [.load rR regHp] (oF + 12) hloadR) (rfl : _ = 1)).mono'
          (Pre' := fun _ => True)
          (Q' := fun e e' => e' = execs [.load rR regHp] e) (t' := 1)
          (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => rfl) le_rfl
        obtain ⟨gSR, hSR⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
          (o := oL + ((lb + 2) + 12 + 1)) (len := Srest.len) (t := Srest.time (γv, (cur?, tc)))
          (fun e => NSerPre w enc regQ hb H (e.data.regs rR) (.prod tA (.prod tB .nat))
            (γv, (cur?, tc)) [] (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))).length e)
          (fun e => e.data.regs rR)
          (fun Rcur e => NSerPre w enc regQ hb H Rcur (.prod tA (.prod tB .nat))
            (γv, (cur?, tc)) [] (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))).length e ∧
            e.data.regs rR = Rcur)
          (WrPost w regQ (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))))
          (fun _ h => ⟨h, rfl⟩)
          (fun Rcur => by
            obtain ⟨gS, hS⟩ := Srest.ok (spec := spec) M p (oF + 13) hb H Rcur (γv, (cur?, tc))
              (accEnd ++ [false]) hSrest'
            have hoF13 : oF + 13 = oL + ((lb + 2) + 12 + 1) := by dsimp only [oF]; omega
            rw [hoF13] at hS
            exact ⟨gS, hS.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩)
        have hLN := det_seq hLoop
          (hNil.mono' (Pre' := Inv 0)
            (Q' := fun e e1 => Inv 0 e ∧ WrPost w regQ accEnd [false] e e1)
            (fun _ ⟨_, _, _, hW, _⟩ =>
              wrPre_mono (by simpa [accEnd, remBits, Nat.sub_zero, List.drop_length,
                encodeListBits] using hW) (by simp))
            (fun _ _ he hq => ⟨he, hq⟩) le_rfl)
          (fun _ _ _ h => h)
        have hLNL := det_seq hLN hLoadR (fun _ _ _ _ => trivial)
        have hAll := det_seq hLNL hSR (fun _ _ _ ⟨⟨_, ⟨x_tbl, p_rest, _, hW0, hHp0, hHC, hm0',
            hmH0, _, _, _, _, hfrL, _, hRrest⟩, hqN⟩, rfl⟩ => by
          set e0 := loopGSum oL (oL + lb + 2) gBk l.length _
          set e1 := gNil e0
          set e2 := execs [.load rR regHp] e1
          have hrC_L : e0.data.regs rC = r0 rC :=
            hfrL rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)
          have hhp_L : e0.data.regs regHp = H :=
            (hfrL regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hHp0
          have hWN : WrPre w regQ (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))).length e1 :=
            wrPre_after_post regQ_ge13
              (wrPre_mono hW0 (by
                dsimp only [remBits]
                simp [List.drop_length, encodeListBits]
                omega))
              hqN
          have hhp_1 : e1.data.regs regHp = H :=
            (hqN.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hhp_L
          have hrC_1 : e1.data.regs rC = r0 rC :=
            (hqN.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hrC_L
          have hm1_H0 : e1.data.mem H = p_rest := by
            rw [hqN.2.1, hrC_L, writeWords_below _ _ _ (by omega), hmH0]
          have hag2 : AgreeOn hb H m0 e2.data.mem := fun a _ ha => by
            change e1.data.mem a = m0 a
            rw [hqN.2.1, hrC_L, writeWords_below _ _ _ (by omega), hm0' a (Or.inl ha),
              writeWords_below _ _ _ (by omega)]
          have hrR_2 : e2.data.regs rR = p_rest := by
            change e1.data.mem (e1.data.regs regHp) = p_rest
            rw [hhp_1, hm1_H0]
          refine ⟨⟨hw0,
            by simpa [e2, exec, rR, rONE] using hWN.one,
            by simpa [e2, exec, rR, rZ] using hWN.zero,
            by simpa [e2, exec, rR, rWR] using hWN.wr,
            by simpa [e2, exec, rR, rC] using hWN.words,
            by simpa [e2, exec, rR, regQ] using hWN.len,
            by simpa [e2, exec, rR, rC] using hWN.fit⟩,
            rfl, by simpa [e2, exec, rR, regHp, rC, hhp_1, hrC_1] using (show H ≤ r0 rC by omega),
            trivial, ?_⟩
          simp only [navFrom, hrR_2]
          exact Repr_stable w enc hag2 (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest hRrest)
        have hTimeBound : loopTSum tBk l.length + 16 + 1 + Srest.time (γv, (cur?, tc)) ≤
            2 + tblEntryTimeSum w Sopt.time l + Srest.time (γv, (cur?, tc)) := by
          have hAux : ∀ k, k ≤ l.length →
              loopTSum tBk k + 16 ≤ 1 + tblEntryTimeSum w Sopt.time (l.drop (l.length - k)) := by
            intro k hk
            induction k with
            | zero => simp [loopTSum, List.drop_length, tblEntryTimeSum]
            | succ k ih =>
                have hk' : l.length - (k + 1) < l.length := by omega
                have hdrop : l.drop (l.length - (k + 1)) =
                    l.get ⟨l.length - (k + 1), hk'⟩ :: l.drop (l.length - k) := by
                  have h1l : l.length - k = (l.length - (k + 1)) + 1 := by omega
                  rw [h1l, ← List.cons_getElem_drop_succ (h := hk')]
                  rfl
                have ih0 := ih (by omega)
                rw [loopTSum, hdrop, tblEntryTimeSum]
                have htBk : tBk k = 9 * w + 38 + Sopt.time (l.get ⟨l.length - (k + 1), hk'⟩) := by
                  dsimp only [tBk]; split_ifs; rfl
                rw [htBk]; omega
          have hL0 := hAux l.length le_rfl
          simp only [Nat.sub_self, List.drop_zero] at hL0
          omega
        refine ⟨_, (DetB.len_eq (len' := ((lb + 2) + 12) + 1 + Srest.len) hAll (by omega)).mono'
          (fun d ⟨⟨x_tbl, p_rest, hW, hHp, hHC, hm0', hm1', hm2', hm3', hIl, hRt, hRr⟩, hmr⟩ => by
            cases hmr
            have hlEq : l.length = tc + 1 := by simp [l]
            refine ⟨x_tbl, p_rest, le_rfl, ?_, hHp, hHC, ?_, hm0', hm1',
              by rw [Nat.sub_self]; exact hm2', by rw [hlEq]; exact hm3',
              by rw [hlEq]; exact hIl, fun _ _ _ _ _ _ _ _ _ => rfl, hRt, hRr⟩
            · simpa [preBits, remBits, totalBits] using hW
            · intro a _
              simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
              exact (writeWords_self hW.words).symm ▸ rfl)
          (fun d _ ⟨_, hmr⟩ ⟨⟨⟨_, ⟨_, _, _, _, _, hHC, hmL, _, _, _, _, _, hfrL, _, _⟩, hqN⟩,
              rfl⟩, hqSR⟩ _ => ?_)
          hTimeBound⟩
        cases hmr
        have heqBits : (accEnd ++ [false]) ++ Srest.bits (γv, (cur?, tc)) = acc ++ totalBits := by
          have hs := hSplitBits 0 (Nat.zero_le _)
          simpa [accEnd, remBits, totalBits, Nat.sub_zero, List.drop_length, encodeListBits,
            List.append_assoc] using congrArg (acc ++ ·) hs
        set e0 := loopGSum oL (oL + lb + 2) gBk l.length d
        set e1 := gNil e0
        set e2 := execs [.load rR regHp] e1
        have hrC_L : e0.data.regs rC = d.data.regs rC :=
          hfrL rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        have hrC_1 : e1.data.regs rC = d.data.regs rC :=
          (hqN.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hrC_L
        have hrC_2 : e2.data.regs rC = d.data.regs rC := by
          simpa [e2, exec, rR, rC] using hrC_1
        have hm1_out : ∀ a, (a < H ∨ d.data.regs rC ≤ a) →
            e1.data.mem a = writeWords d.data.mem (d.data.regs rC)
              (packBits w (accEnd ++ [false])) a := by
          intro a ha
          rw [hqN.2.1, hrC_L]
          rcases ha with haH | haC
          · rw [writeWords_below _ _ _ (by omega), hmL a (Or.inl haH),
              writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
          · set ws₁ := packBits w accEnd
            set ws₂ := packBits w (accEnd ++ [false])
            have hle : ws₁.length ≤ ws₂.length := packBits_length_mono hw0 (by simp)
            by_cases hin : a < d.data.regs rC + ws₂.length
            · have hi : a - d.data.regs rC < ws₂.length := by omega
              have heqA : d.data.regs rC + (a - d.data.regs rC) = a := by omega
              rw [← heqA, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
            · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hmL a (Or.inr haC),
                writeWords_out _ _ _ _ (Or.inr (by omega)),
                writeWords_out _ _ _ _ (Or.inr (by omega))]
        refine ⟨by rw [hqSR.1, heqBits], fun a ha => ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
        · rw [hqSR.2.1, hrC_2]
          change writeWords e1.data.mem (d.data.regs rC)
            (packBits w ((accEnd ++ [false]) ++ Srest.bits (γv, (cur?, tc)))) a = _
          rw [heqBits]
          rcases ha with haH | haC
          · rw [writeWords_below _ _ _ (by omega), hm1_out a (Or.inl haH),
              writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
          · set ws₁ := packBits w (accEnd ++ [false])
            set ws₂ := packBits w (acc ++ totalBits)
            have hle : ws₁.length ≤ ws₂.length := by
              dsimp only [ws₁, ws₂]; rw [← heqBits]
              exact packBits_length_mono hw0 (by simp)
            by_cases hin : a < d.data.regs rC + ws₂.length
            · have hi : a - d.data.regs rC < ws₂.length := by omega
              have heqA : d.data.regs rC + (a - d.data.regs rC) = a := by omega
              rw [← heqA, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
            · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hm1_out a (Or.inr haC),
                writeWords_out _ _ _ _ (Or.inr (by omega)),
                writeWords_out _ _ _ _ (Or.inr (by omega))]
        · have he2 : e2.data.regs i = e1.data.regs i := by simp [e2, exec, i7]
          rw [hqSR.2.2 i i1 i2 i3 i4 i5 i6 i8, he2, hqN.2.2 i i1 i2 i3 i4 i5 i6 i8,
            hfrL i i1 i2 i3 i4 i5 i6 i7 i8]
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p)
          oL (((lb + 2) + 12) + 1 + Srest.len)
          (2 + tblEntryTimeSum w Sopt.time l + Srest.time (γv, (cur?, tc)))
          id (fun _ _ => False)).mono'
          (fun _ ⟨⟨_, _, hW, _⟩, _⟩ => absurd hW.wpos hw0) (fun _ _ _ h => h.elim) le_rfl⟩
    obtain ⟨gRest, hRest0⟩ := hRest
    have hSetupMem : ∀ (c : RAMCfg numRegs),
        c.data.regs regHp = H → c.data.regs rONE = 1 → c.data.regs rZ = 0 →
        c.data.regs rX = navFrom c.data.mem R π →
        (execs fig8TailSetup c).data.mem =
          Function.update
            (Function.update
              (Function.update
                (Function.update c.data.mem H (c.data.mem (navFrom c.data.mem R π + 1)))
                (H + 1) (c.data.mem (navFrom c.data.mem R π)))
              (H + 2) 0)
            (H + 3)
            (c.data.mem (c.data.mem (c.data.mem (navFrom c.data.mem R π + 1) + 1) + 1) + 1) := by
      intro c hhp h1o hZ0 hX
      simp only [regHp, rONE, rZ, rX] at hhp h1o hZ0 hX
      simp [fig8TailSetup, exec, RAMData.set, RAMBinOp.eval,
        regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hhp, h1o, hZ0, hX, Nat.add_assoc]
    have hSR_all := det_seq hSetupB hRest0 (fun c _ ⟨hc', hX⟩ rfl => by
      obtain ⟨_, _, hxH, hRtbl, hRrest⟩ := hc'.base.repr
      have htcEq : c.data.mem (c.data.mem (c.data.mem (navFrom c.data.mem R π + 1) + 1) + 1) =
          tc := hRrest.2.2.2.2.2.2.2.2.1
      set d := execs fig8TailSetup c
      set p_tail := navFrom c.data.mem R π
      have hhp : c.data.regs regHp = H := hc'.hpEq
      have h1o : c.data.regs rONE = 1 := hc'.base.wrPre.one
      have hZ0 : c.data.regs rZ = 0 := hc'.base.wrPre.zero
      have hH4 : H + 4 ≤ c.data.regs rC := hc'.hp4LeC
      have hdMem := hSetupMem c hhp h1o hZ0 hX
      have hdm_out : ∀ a, (a < H ∨ c.data.regs rC ≤ a) → d.data.mem a = c.data.mem a := by
        intro a ha
        rw [hdMem,
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      have hag : AgreeOn hb H c.data.mem d.data.mem :=
        fun a _ ha => hdm_out a (Or.inl ha)
      refine ⟨c.data.mem p_tail, c.data.mem (p_tail + 1), ?_,
        by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, regHp] using hhp,
        by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rC] using hH4,
        ?_, ?_, ?_, ?_, ?_,
        Repr_stable w enc hag (.tbl u) vrTbl _ hRtbl,
        Repr_stable w enc hag (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) _ hRrest⟩
      · obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hc'.base.wrPre
        refine ⟨hw0,
          by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rONE] using ho0,
          by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rZ] using hz0,
          by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rWR] using hwr0,
          fun j hj => ?_,
          by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, regQ] using hl0,
          by simpa [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rC] using hf0⟩
        have hdrC : d.data.regs rC = c.data.regs rC := by
          simp [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rC]
        rw [hdrC, hdm_out (c.data.regs rC + j) (Or.inr (Nat.le_add_right _ _))]
        exact hwd0 j hj
      · rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [hdMem, Function.update_of_ne (by omega), Function.update_self]
      · rw [hdMem, Function.update_self, htcEq]
      · simp only [rONE, rX] at h1o hX
        simp [d, fig8TailSetup, exec, RAMData.set, Function.update, RAMBinOp.eval,
          regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, h1o, hX, htcEq])
    have hSR_all' := DetB.len_eq
      (len' := 15 + (((lb + 2) + 12) + (1 + Srest.len)))
      (hSR_all.mono' (Q' := TWrPost4 w H regQ acc totalBits) (fun _ h => h)
        (fun c _ ⟨hc', hX⟩ ⟨rfl, hq⟩ => by
          obtain ⟨hl, hm, hr⟩ := hq
          set d := execs fig8TailSetup c
          have hhp : c.data.regs regHp = H := hc'.hpEq
          have h1o : c.data.regs rONE = 1 := hc'.base.wrPre.one
          have hZ0 : c.data.regs rZ = 0 := hc'.base.wrPre.zero
          have hH4 : H + 4 ≤ c.data.regs rC := hc'.hp4LeC
          have hdrC : d.data.regs rC = c.data.regs rC := by
            simp [d, fig8TailSetup, exec, rT, rD, rI, rN, rSB, rC]
          have hdMem := hSetupMem c hhp h1o hZ0 hX
          have hdm_out : ∀ a, (a < H ∨ c.data.regs rC ≤ a) → d.data.mem a = c.data.mem a := by
            intro a ha
            rw [hdMem,
              Function.update_of_ne (by omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
          refine ⟨hl, fun a ha => ?_, fun i i1 i2 i3 i4 i5 i6 i7 i8 => ?_⟩
          · have ha' : a < H ∨ d.data.regs rC ≤ a := by rwa [hdrC]
            rw [hm a ha', hdrC]
            rcases ha with haH | haC
            · rw [writeWords_below _ _ _ (by omega), hdm_out a (Or.inl haH),
                writeWords_below _ _ _ (by omega)]
            · set ws := packBits w (acc ++ totalBits)
              by_cases hin : a < c.data.regs rC + ws.length
              · have hi : a - c.data.regs rC < ws.length := by omega
                have heqA : c.data.regs rC + (a - c.data.regs rC) = a := by omega
                rw [← heqA, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
              · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hdm_out a (Or.inr haC),
                  writeWords_out _ _ _ _ (Or.inr (by omega))]
          · rw [hr i i1 i2 i3 i4 i5 i6 i7 i8]
            simp [d, fig8TailSetup, exec, i2, i3, i4, i5, i6])
        le_rfl)
      (by omega)
    dsimp only [l, lb, totalBits] at hSR_all' ⊢
    exact ⟨_, DetB.len_eq
      (len' := (navCode π).length + (15 + (((42 + Sopt.len) + 2) + (12 + (1 + Srest.len)))))
      ((det_after_navTSer4 regQ_ge13 hnav hSR_all').mono'
        (t' := (navCode π).length + 17 + tblEntryTimeSum w Sopt.time
          ((List.range (tc + 1)).map vrTbl) + Srest.time (γv, (cur?, tc)))
        (fun _ h => h) (fun _ _ _ hq => hq) (by omega))
      (by omega)⟩

/-- Serializer for `fig8StTailT = .prod (.tbl (.opt fsRecvStT)) fig8StRestT` using `[H, H + 4)`
for `[restPtr, x_tbl, idx, rem]`. -/
@[expose] def fig8StTailSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool) :
    TSer4 w (aEnc ℓ Pt) regQ (fig8StTailT ℓ Pt) π :=
  tser4TblPrefixRest (optRecvSer (ℓ := ℓ) (Pt := Pt) w)
    (flatNSer (ℓ := ℓ) (Pt := Pt) w (fig8StRestT ℓ Pt) (rfl : tyFlat _ = true) []) π

/-- `TSer4` serializer for `fig8StT` (`PartyState`). -/
@[expose] def fig8StSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool) :
    TSer4 w (aEnc ℓ Pt) regQ (fig8StT (ℓ := ℓ) (Pt := Pt)) π :=
  tser4Prod regQ_ge13
    (flatNSer w .bool (rfl : tyFlat _ = true) (π ++ [false]))
    (tser4Prod regQ_ge13
      (flatNSer w BV256 (rfl : tyFlat _ = true) ((π ++ [true]) ++ [false]))
      (tser4Prod regQ_ge13
        (flatNSer w (.opt fsSendStT) (rfl : tyFlat _ = true) (((π ++ [true]) ++ [true]) ++ [false]))
        (fig8StTailSer w (((π ++ [true]) ++ [true]) ++ [true]))))

/-- **Shared untagged 3-arm `(fig8SmCodec ℓ Pt).R` (`= (fig8SmCodecDF ℓ Pt).R`) root `TSer4`
serializer**, reusable across `Fig8Slice` and `OuterDFSlice`. -/
@[expose] def fig8SmRTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    TSer4 w (aEnc ℓ Pt) regQ (fig8SmCodec ℓ Pt).R [] :=
  tser4UntaggedSum regQ_ge13
    (ofTSerI (ofNSerI (flatNSer w (.opt fig8CtT) (rfl : tyFlat _ = true) [true])))
    (tser4UntaggedSum regQ_ge13
      (ofTSerI (ofNSerI (flatNSer w (.opt (smRrT (.prod lpubT PlainT))) (rfl : tyFlat _ = true)
        ([true] ++ [true]))))
      (tser4Opt regQ_ge13 (fig8StSer w (([true] ++ [true]) ++ [false]))))

/-- Wrapped phase-serializer code block for `(fig8SmCodec ℓ Pt).R` (`= (fig8SmCodecDF ℓ Pt).R`). -/
@[expose] def fig8SmRSerCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (o : Nat) :
    List (RAMInstr numRegs) :=
  nwTSer4Code (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w) regX o

@[expose] def fig8SmRSerLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) : Nat :=
  11 + (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).len

theorem fig8SmRSerCode_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w o : Nat) :
    (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o).length = fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w :=
  nwTSer4Code_length (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w) regX o

private theorem encodeListBits_optRecv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    ∀ xs : List (Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote),
      encodeListBits (optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits xs =
        BitCodec.encode (xs.map (Option.map fsRecvStOfV))
  | [] => rfl
  | o :: xs => by
      dsimp only [encodeListBits, List.map]
      rw [optRecvSer_bits, encodeListBits_optRecv w xs]
      rfl

/-- Arm 0 of `fig8SmRTSer` emits `BitCodec.encode (o.map fig8CtOfV)`. -/
theorem fig8SmRTSer_bits_arm0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (o : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o) =
      BitCodec.encode (o.map fig8CtOfV) := by
  dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI]
  erw [flatNSer_bits]
  exact sLay_opt_map_layEnc (msgT := fig8CtT) _ fig8CtOfV
    (fun x => sLay_fig8Ct_layEnc (tyFlat_noTbl fig8CtT rfl) x) o

/-- Arm 1 of `fig8SmRTSer` emits `BitCodec.encode (o.map (smRrDec ...))`. -/
theorem fig8SmRTSer_bits_arm1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (o : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl o)) =
      BitCodec.encode (o.map (smRrDec fun (pv, m) => (lpubOfV pv, m))) := by
  dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI]
  erw [flatNSer_bits]
  refine sLay_opt_map_layEnc (msgT := smRrT (.prod lpubT PlainT)) _
    (smRrDec fun (pv, m) => (lpubOfV pv, m)) (fun x => ?_) o
  exact sLay_smRr_layEnc (tyFlat_noTbl (smRrT (.prod lpubT PlainT)) rfl)
    (fun (pv, m) => (lpubOfV pv, m))
    (fun (pv, m) => by
      erw [sLay_layEnc]
      change ((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv ++ BitCodec.encode m =
        BitCodec.encode (lpubOfV pv) ++ BitCodec.encode m
      rw [bitCodec_lpub _ pv]) x

/-- Arm 2 of `fig8SmRTSer` emits `BitCodec.encode (o.map fig8StOfV)`. -/
theorem fig8SmRTSer_bits_arm2 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (o : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr o)) =
      BitCodec.encode (o.map fig8StOfV) := by
  cases o with
  | none => rfl
  | some s =>
      rcases s with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      dsimp only [fig8SmRTSer, tser4UntaggedSum, tser4Opt, fig8StSer, tser4Prod, fig8StTailSer,
        tser4TblPrefixRest]
      erw [flatNSer_bits, flatNSer_bits, flatNSer_bits, flatNSer_bits, encodeListBits_optRecv]
      rw [List.map_map]
      have hp : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) p =
          BitCodec.encode (boolToParty p) := by
        rw [encode_boolToParty]; simp [sLay, layEnc]; rfl
      have hrk : layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by
        simp [sLay, layEnc]; rfl
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT)
        (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hrest : layEnc (aEnc ℓ Pt) (sLay ℓ Pt (fig8StRestT ℓ Pt) (tyFlat_noTbl _ rfl))
          (γv, (cur?, tc)) =
          BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc) := by
        have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
        have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
        simp only [fig8StRestT, sLay, layEnc]
        exact congrArg₂ (· ++ ·) hcka (congrArg₂ (· ++ ·) hcur rfl)
      rw [hp, hrk, hvs, hrest]
      rfl

theorem fig8SmRTSer_bits_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none) = [false] := rfl

/-- Linear step bound on `fig8SmRTSer` across all three arms. -/
theorem fig8SmRTSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (r : (fig8SmCodec ℓ Pt).R.denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).time r ≤
      (9 * w + 160) * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r).length + 512 := by
  rcases r with ct? | (rr? | st?)
  · have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fig8CtT) rfl
      [true] ct?
    have hc : flatTimeConst (Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) [true] ≤ 450 := by
      simp only [flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      omega
    have hnav : (navCode ([] : List Bool)).length = 1 := rfl
    have h48 : 48 * ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fig8CtT) rfl
        [true]).bits ct?).length ≤
        (9 * w + 160) * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI, flatNSer] at h48 ⊢
    rw [hnav]
    omega
  · have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.opt (smRrT (.prod lpubT PlainT))) rfl ([true] ++ [true]) rr?
    have hc : flatTimeConst (Ty.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
        ([true] ++ [true]) ≤ 500 := by
      simp only [flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      omega
    have hnav0 : (navCode ([] : List Bool)).length = 1 := rfl
    have hnav1 : (navCode ([] ++ [true])).length = 3 := rfl
    have h48 : 48 * ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.opt (smRrT (.prod lpubT PlainT))) rfl ([true] ++ [true])).bits rr?).length ≤
        (9 * w + 160) * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI, flatNSer] at h48 ⊢
    rw [hnav0, hnav1]
    omega
  · cases st? with
    | none =>
        have ht : (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inr (.inr none)) = 35 := rfl
        rw [ht]
        simp [fig8SmRTSer, tser4UntaggedSum, tser4Opt]
    | some s =>
        rcases s with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
        let πs : List Bool := ([true] ++ [true]) ++ [false]
        have hpT := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl
          (πs ++ [false]) p
        have hrkT := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 BV256 rfl
          ((πs ++ [true]) ++ [false]) rk
        have hvsT := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fsSendStT) rfl
          (((πs ++ [true]) ++ [true]) ++ [false]) vs?
        have hrestT := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (fig8StRestT ℓ Pt) rfl [] (γv, (cur?, tc))
        have htblT := tblEntryTimeSum_le (ℓ := ℓ) (Pt := Pt) w ((List.range (tc + 1)).map vrTbl)
        have hpc : flatTimeConst (Ty.bool (S := atomicSig ℓ Pt)) (πs ++ [false]) ≤ 25 := by
          simp only [πs, flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          omega
        have hrkc : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) ((πs ++ [true]) ++ [false]) ≤ 32 := by
          simp only [πs, flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          omega
        have hvsc : flatTimeConst (Ty.opt (fsSendStT (ℓ := ℓ) (Pt := Pt)))
            (((πs ++ [true]) ++ [true]) ++ [false]) ≤ 125 := by
          simp only [πs, flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          omega
        have hrc : flatTimeConst (fig8StRestT ℓ Pt) [] ≤ 140 := by
          simp only [flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          omega
        have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
        have hn1 : (navCode ([] ++ [true])).length = 3 := rfl
        have hn2 : (navCode (([] ++ [true]) ++ [true])).length = 5 := rfl
        have hn3 : (navCode (((([true] ++ [true]) ++ [false]) ++ [true]) ++ [true] ++ [true])).length =
            12 := rfl
        set M := 9 * w + 160
        dsimp only [fig8SmRTSer, tser4UntaggedSum, tser4Opt, fig8StSer, tser4Prod,
          fig8StTailSer, tser4TblPrefixRest, flatNSer] at hpT hrkT hvsT hrestT ⊢
        set b1 := ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl
          (πs ++ [false])).bits p).length
        set b2 := ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 BV256 rfl
          ((πs ++ [true]) ++ [false])).bits rk).length
        set b3 := ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fsSendStT) rfl
          (((πs ++ [true]) ++ [true]) ++ [false])).bits vs?).length
        set b4 := (encodeListBits (optRecvSer (ℓ := ℓ) (Pt := Pt) w).bits
          ((List.range (tc + 1)).map vrTbl)).length
        set b5 := ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (fig8StRestT ℓ Pt) rfl
          []).bits (γv, (cur?, tc))).length
        have hm1 : 48 * b1 ≤ M * b1 := Nat.mul_le_mul_right _ (by omega)
        have hm2 : 48 * b2 ≤ M * b2 := Nat.mul_le_mul_right _ (by omega)
        have hm3 : 48 * b3 ≤ M * b3 := Nat.mul_le_mul_right _ (by omega)
        have hm4 : (9 * w + 139) * b4 ≤ M * b4 := Nat.mul_le_mul_right _ (by omega)
        have hm5 : 48 * b5 ≤ M * b5 := Nat.mul_le_mul_right _ (by omega)
        rw [hn0, hn1, hn2, hn3]
        simp only [List.length_cons, List.length_append]
        calc 1 + 4 + (3 + 4 + (5 + 18 +
              ((flatSer (w := w) regQ_ge13 .bool rfl (πs ++ [false])).time p +
               ((flatSer (w := w) regQ_ge13 BV256 rfl ((πs ++ [true]) ++ [false])).time rk +
                ((flatSer (w := w) regQ_ge13 (.opt fsSendStT) rfl
                    (((πs ++ [true]) ++ [true]) ++ [false])).time vs? +
                 (12 + 17 + tblEntryTimeSum w (optRecvSer w).time ((List.range (tc + 1)).map vrTbl) +
                  (flatSer (w := w) regQ_ge13 (fig8StRestT ℓ Pt) rfl []).time (γv, (cur?, tc))))))))
            ≤ 386 + (M * b1 + M * b2 + M * b3 + M * b4 + M * b5) := by omega
          _ ≤ M * (b1 + (b2 + (b3 + (b4 + b5))) + 1) + 512 := by nlinarith


/-! ### Exact `nativeWire` / `(gameOf _).decR = Cd.rdec` Round-Trip on `Fig8G` and `Fig8DFG` -/

/-- `nativeWire d` decodes `BitCodec.encode v` back to `v` for any `LawfulBitCodec`. -/
theorem nativeWire_decodeOut_eq {α : Type} [BitCodec α] (h : LawfulBitCodec α) (d v : α) :
    (nativeWire d).decodeOut (BitCodec.encode v) = v := by
  have hd : BitCodec.decode (α := α) (BitCodec.encode v) = some (v, []) := by
    simpa only [List.append_nil] using h v []
  simp [nativeWire, WireCodec.decodeOut, hd]

private theorem lawful_fig8C {Pt : Type} [BitCodec Pt] (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) :=
  lawfulBitCodec_prod
    (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hPt))
    (lawfulBitCodec_prod lawfulBitCodec_nat
      (lawfulBitCodec_prod
        (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8))
          (lawfulBitCodec_bitVec 64))
        (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))))

private theorem lawful_fig8RecvResult {ℓ : ℕ} :
    LawfulBitCodec (CryptoGames.SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ)) := by
  delta instBitCodecSMRecvResult
  refine lawful_via
    (lawfulBitCodec_option
      (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_prod lawfulBitCodec_nat
          (lawfulBitCodec_option
            (lawfulBitCodec_prod lawful_libsignalMsgPublicPart
              (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))))))) ?_
  rintro (_ | ⟨_, _, _⟩) <;> rfl

/-- Lossless round-trip of `instBitCodecPartyState` on every `PartyState` satisfying
`∀ k > s.tcur, s.vR k = none`. -/
theorem decode_encode_partyState_of_vR_gt_tcur {Pt : Type} [BitCodec Pt]
    (hPt : LawfulBitCodec Pt)
    (s : PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (hvR : ∀ k > s.tcur, s.vR k = none) (rest : List Bool) :
    BitCodec.decode (BitCodec.encode s ++ rest) = some (s, rest) := by
  have hSS : LawfulBitCodec (RatchetSenderState (BitVec 256)) := by
    delta instBitCodecRatchetSenderState
    exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat)
      (fun x => by cases x; rfl)
  have hRS : LawfulBitCodec (RatchetReceiverState (BitVec 256) (BitVec 256)) := by
    delta instBitCodecRatchetReceiverState
    exact lawful_via
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
        (lawfulBitCodec_prod lawfulBitCodec_nat
          (lawfulBitCodec_list (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_bitVec 256)))))
      (fun x => by cases x; rfl)
  have hCKA : LawfulBitCodec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) := by
    delta instBitCodecDDHState
    exact lawful_via (lawfulBitCodec_sum hPt (lawfulBitCodec_bitVec 256))
      (by rintro (_ | _) <;> rfl)
  have hTup :=
    lawfulBitCodec_prod lawful_party
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
        (lawfulBitCodec_prod (lawfulBitCodec_option hSS)
          (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_option hRS))
            (lawfulBitCodec_prod hCKA
              (lawfulBitCodec_prod (lawfulBitCodec_option hPt) lawfulBitCodec_nat)))))
  let tup := (s.id, s.root, s.vS, (List.range (s.tcur + 1)).map s.vR, s.γ, s.curCkaMsg, s.tcur)
  change Option.map
      (fun (p : (Party × BitVec 256 × Option (RatchetSenderState (BitVec 256)) ×
          List (Option (RatchetReceiverState (BitVec 256) (BitVec 256))) ×
          CryptoGames.CKA.DDH.State (BitVec 256) Pt × Option Pt × ℕ) × List Bool) =>
        (PartyState.mk p.1.1 p.1.2.1 p.1.2.2.1 (fun t => p.1.2.2.2.1.getD t none)
          p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2, p.2))
      (BitCodec.decode (BitCodec.encode tup ++ rest)) = some (s, rest)
  rw [hTup tup rest]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  cases s with
  | mk id0 root0 vS0 vR0 γ0 cur0 tcur0 =>
      dsimp only [tup] at hvR ⊢
      congr 1
      funext k
      by_cases hk : k < tcur0 + 1
      · have hlen : k < ((List.range (tcur0 + 1)).map vR0).length := by simp [hk]
        simp [List.getD, List.getElem?_eq_getElem hlen]
      · have hge : ((List.range (tcur0 + 1)).map vR0).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        exact (hvR k (by omega)).symm

private theorem decode_encode_opt_fig8St {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : LawfulBitCodec Pt)
    (o : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvR : match o with
      | none => True
      | some (_, (_, (_, (vrTbl, (_, (_, tc)))))) => ∀ k > tc, vrTbl k = none) :
    (nativeWire none).decodeOut (BitCodec.encode (o.map fig8StOfV)) = o.map fig8StOfV := by
  cases o with
  | none => rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      dsimp only at hvR
      let s := fig8StOfV (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))
      have hs : ∀ k > s.tcur, s.vR k = none := by
        intro k hk
        change (vrTbl k).map fsRecvStOfV = none
        have hgt : k > tc := hk
        rw [hvR k hgt]
        rfl
      have hdec := decode_encode_partyState_of_vR_gt_tcur hPt s hs []
      rw [List.append_nil] at hdec
      have hopt : BitCodec.decode (BitCodec.encode (some s)) = some (some s, []) := by
        change Option.map (fun p => (some p.1, p.2)) (BitCodec.decode (BitCodec.encode s)) =
          some (some s, [])
        rw [hdec]
        rfl
      change (nativeWire none).decodeOut (BitCodec.encode (some s)) = some s
      simp [nativeWire, WireCodec.decodeOut, hopt]

/-- Output matching relation between a `Fig8G Pt ℓ` query `q` and a DSL response
`r : (fig8SmCodec ℓ Pt).R.denote` (also satisfied unconditionally by `.inl none`, `.inr (.inl none)`,
and `.inr (.inr none)` for **every** query `q`, covering `dummyFig8SmRed` and abort branches). -/
@[expose] def Fig8RMatch {ℓ : ℕ} {Pt : Type}
    (q : (Fig8G Pt ℓ).Domain) (r : (fig8SmCodec ℓ Pt).R.denote) : Prop :=
  r = .inl none ∨ r = .inr (.inl none) ∨ r = .inr (.inr none) ∨
  match q, r with
  | .inl (.inl (.inl (.inl _))), .inl _ => True
  | .inl (.inl (.inl (.inr _))), .inl _ => True
  | .inl (.inl (.inr _)), .inr (.inl _) => True
  | .inl (.inr _), .inr (.inl _) => True
  | .inr _, .inr (.inr none) => True
  | .inr _, .inr (.inr (some (_, (_, (_, (vrTbl, (_, (_, tc)))))))) =>
      ∀ k > tc, vrTbl k = none
  | _, _ => False

/-- Output matching relation between a `Fig8DFG Pt ℓ` query `q` and a DSL response
`r : (fig8SmCodecDF ℓ Pt).R.denote`. -/
@[expose] def Fig8DFRMatch {ℓ : ℕ} {Pt : Type}
    (q : (Fig8DFG Pt ℓ).Domain) (r : (fig8SmCodecDF ℓ Pt).R.denote) : Prop :=
  r = .inl none ∨ r = .inr (.inl none) ∨ r = .inr (.inr none) ∨
  match q, r with
  | .inl (.inl (.inl (.inl (.inl _)))), .inl _ => True
  | .inl (.inl (.inl (.inl (.inr _)))), .inl _ => True
  | .inl (.inl (.inl (.inr _))), .inr (.inl _) => True
  | .inl (.inl (.inr _)), .inr (.inl _) => True
  | .inl (.inr _), .inr (.inr none) => True
  | .inl (.inr _), .inr (.inr (some (_, (_, (_, (vrTbl, (_, (_, tc)))))))) =>
      ∀ k > tc, vrTbl k = none
  | .inr _, .inr (.inl _) => True
  | _, _ => False

theorem fig8RMatch_inl_none {ℓ : ℕ} {Pt : Type} (q : (Fig8G Pt ℓ).Domain) :
    Fig8RMatch q (.inl none) := Or.inl rfl

theorem fig8DFRMatch_inl_none {ℓ : ℕ} {Pt : Type} (q : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch q (.inl none) := Or.inl rfl

/-- **Exact `(gameOf (Fig8G Pt ℓ)).decR q bs = (fig8SmCodec ℓ Pt).rdec q r` round-trip** on all
`Fig8RMatch q r` outputs. -/
theorem fig8SmR_decR_eq_rdec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hPt : LawfulBitCodec Pt)
    (w : Nat) (q : (Fig8G Pt ℓ).Domain) (r : (fig8SmCodec ℓ Pt).R.denote)
    (hm : Fig8RMatch q r) :
    (gameOf (Fig8G Pt ℓ)).decR q ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) =
      (fig8SmCodec ℓ Pt).rdec q r := by
  rcases hm with rfl | rfl | rfl | hm'
  · rw [fig8SmRTSer_bits_inl_none]
    rcases q with (((_ | _) | _) | _) | _ <;> rfl
  · have hb : (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none)) = [false] := rfl
    rw [hb]
    rcases q with (((_ | _) | _) | _) | _ <;> rfl
  · have hb : (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none)) = [false] := rfl
    rw [hb]
    rcases q with (((_ | _) | _) | _) | _ <;> rfl
  · rcases q with (((q0 | q1) | q2) | q3) | q4
    · rcases r with ct? | (rr? | st?)
      · rw [fig8SmRTSer_bits_arm0]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option (lawful_fig8C hPt)) none
          (ct?.map fig8CtOfV)
      · exact hm'.elim
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · rw [fig8SmRTSer_bits_arm0]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option (lawful_fig8C hPt)) none
          (ct?.map fig8CtOfV)
      · exact hm'.elim
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm1]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option lawful_fig8RecvResult) none
          (rr?.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
            fun (pv, m) => (lpubOfV pv, m)))
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm1]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option lawful_fig8RecvResult) none
          (rr?.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
            fun (pv, m) => (lpubOfV pv, m)))
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm2]
        exact decode_encode_opt_fig8St hPt st? (by
          cases st? with
          | none => exact trivial
          | some s => rcases s with ⟨_, _, _, _, _, _, _⟩; exact hm')

/-- **Exact `(gameOf (Fig8DFG Pt ℓ)).decR q bs = (fig8SmCodecDF ℓ Pt).rdec q r` round-trip** on all
`Fig8DFRMatch q r` outputs. -/
theorem fig8SmDFR_decR_eq_rdec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hPt : LawfulBitCodec Pt)
    (w : Nat) (q : (Fig8DFG Pt ℓ).Domain) (r : (fig8SmCodecDF ℓ Pt).R.denote)
    (hm : Fig8DFRMatch q r) :
    (gameOf (Fig8DFG Pt ℓ)).decR q ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) =
      (fig8SmCodecDF ℓ Pt).rdec q r := by
  rcases hm with rfl | rfl | rfl | hm'
  · rw [fig8SmRTSer_bits_inl_none]
    rcases q with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · have hb : (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none)) = [false] := rfl
    rw [hb]
    rcases q with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · have hb : (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none)) = [false] := rfl
    rw [hb]
    rcases q with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · rcases q with ((((q0 | q1) | q2) | q3) | q4) | q5
    · rcases r with ct? | (rr? | st?)
      · rw [fig8SmRTSer_bits_arm0]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option (lawful_fig8C hPt)) none
          (ct?.map fig8CtOfV)
      · exact hm'.elim
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · rw [fig8SmRTSer_bits_arm0]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option (lawful_fig8C hPt)) none
          (ct?.map fig8CtOfV)
      · exact hm'.elim
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm1]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option lawful_fig8RecvResult) none
          (rr?.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
            fun (pv, m) => (lpubOfV pv, m)))
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm1]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option lawful_fig8RecvResult) none
          (rr?.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
            fun (pv, m) => (lpubOfV pv, m)))
      · exact hm'.elim
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm2]
        exact decode_encode_opt_fig8St hPt st? (by
          cases st? with
          | none => exact trivial
          | some s => rcases s with ⟨_, _, _, _, _, _, _⟩; exact hm')
    · rcases r with ct? | (rr? | st?)
      · exact hm'.elim
      · rw [fig8SmRTSer_bits_arm1]
        exact nativeWire_decodeOut_eq (lawfulBitCodec_option lawful_fig8RecvResult) none
          (rr?.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
            fun (pv, m) => (lpubOfV pv, m)))
      · exact hm'.elim

end TailSer4


/-! ## 3. Concrete 1-Stage `CodecCode`s (`fig8SmCodecCode`, `fig8SmDFCodecCode`), `fig8NativeRedCode`, and `phaseOverhead` -/

section ConcreteFig8CodecCode

/-- Phase deserializer family for `fig8SmCodec ℓ Pt`: `.unit` and `.bool` via `phaseDesCode`,
and `(fig8SmCodec ℓ Pt).Q` (5-arm `.sum`) via `fig8SmQDesCode`. -/
@[expose] def fig8SmDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) : Ty (atomicSig ℓ Pt) → Nat → RAMProgram numRegs
  | .unit, o => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial o
  | .bool, o => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o
  | _, o => fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw o

@[expose] def fig8SmDesLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) : Ty (atomicSig ℓ Pt) → Nat
  | .unit => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
  | .bool => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
  | _ => fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw

/-- Phase deserializer family for `fig8SmCodecDF ℓ Pt`: `.unit` and `.bool` via `phaseDesCode`,
and `(fig8SmCodecDF ℓ Pt).Q` (6-arm `.sum`) via `fig8SmDFQDesCode`. -/
@[expose] def fig8SmDFDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) : Ty (atomicSig ℓ Pt) → Nat → RAMProgram numRegs
  | .unit, o => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial o
  | .bool, o => phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o
  | _, o => fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw o

@[expose] def fig8SmDFDesLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) : Ty (atomicSig ℓ Pt) → Nat
  | .unit => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial
  | .bool => phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial
  | _ => fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw

/-- Shared phase serializer family for `fig8SmCodec ℓ Pt` and `fig8SmCodecDF ℓ Pt`:
`.unit` and `.bool` via `flatSer`, and `(fig8SmCodec ℓ Pt).R` (`= (fig8SmCodecDF ℓ Pt).R`) via
`fig8SmRSerCode`. -/
@[expose] def fig8SmSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) : Ty (atomicSig ℓ Pt) → Nat → RAMProgram numRegs
  | .unit, o =>
      nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .unit rfl []) regX o
  | .bool, o =>
      nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .bool rfl []) regX o
  | _, o => fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o

@[expose] def fig8SmSerLen {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .unit rfl []).len + 5
  | .bool => 5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 .bool rfl []).len + 5
  | _ => fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w

/-- **Concrete bit-exact `CodecCode` for `(fig8SmCodec ℓ Pt)` (`Fig8G Pt ℓ`)** with `rIn = .unit`,
`aIn = .unit`, `aOut = .bool`, `out = .bool`. -/
@[expose] def fig8SmCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des := fig8SmDesCode (ℓ := ℓ) (Pt := Pt) w hw
  ser := fig8SmSer (ℓ := ℓ) (Pt := Pt) w
  desLen := fig8SmDesLen (ℓ := ℓ) (Pt := Pt) w hw
  serLen := fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w
  tD := tD
  tS := tS
  des_length t o := by
    cases t <;> first | exact phaseDesCode_length w hw _ _ o | exact fig8SmQDesCode_length w hw o
  ser_length t o := by
    cases t <;> first | exact nwSerCode_length _ regX o | exact fig8SmRSerCode_length w o

/-- **Concrete bit-exact `CodecCode` for `(fig8SmCodecDF ℓ Pt)` (`Fig8DFG Pt ℓ`)** with
`rIn = .unit`, `aIn = .unit`, `aOut = .bool`, `out = .bool`. -/
@[expose] def fig8SmDFCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) : CodecCode (atomicSig ℓ Pt) where
  des := fig8SmDFDesCode (ℓ := ℓ) (Pt := Pt) w hw
  ser := fig8SmSer (ℓ := ℓ) (Pt := Pt) w
  desLen := fig8SmDFDesLen (ℓ := ℓ) (Pt := Pt) w hw
  serLen := fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w
  tD := tD
  tS := tS
  des_length t o := by
    cases t <;> first | exact phaseDesCode_length w hw _ _ o | exact fig8SmDFQDesCode_length w hw o
  ser_length t o := by
    cases t <;> first | exact nwSerCode_length _ regX o | exact fig8SmRSerCode_length w o

/-- Closed `Phase.DesOK` for `.unit` (`w + 22 ≤ T`). -/
theorem phaseDesCode_unit_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (hT : w + 22 ≤ T)
    (hc : BlockAt p o (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial) hb T .unit
      (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOK (spec := spec) hw hPt .unit rfl M p o hb T _
    (fun bs v hbs => by
      cases v
      subst hbs
      have hnil : (BitCodec.encode ()).length = 0 := encode_unit_length ()
      refine ⟨(sLayPt_layEnc .unit trivial ()).symm, trivial, ?_⟩
      rw [hnil]
      change 4 + ((1 + 1) * (0 + 1) + w + 16) ≤ T
      omega)
    (by omega) hc

/-- Closed `Phase.DesOK` for `.bool` (`w + 72 ≤ T`). -/
theorem phaseDesCode_bool_desOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (hT : w + 72 ≤ T)
    (hc : BlockAt p o (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial) hb T .bool
      (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOK (spec := spec) hw hPt .bool rfl M p o hb T _
    (fun bs v hbs => by
      subst hbs
      have h1 : (BitCodec.encode v).length = 1 := encode_bool_length v
      refine ⟨(sLayPt_layEnc .bool trivial v).symm, trivial, ?_⟩
      rw [h1]
      change 4 + ((25 + 1) * (1 + 1) + w + 16) ≤ T
      omega)
    (by omega) hc

/-- Closed `SerNatOKP` for `fig8SmSer w .unit` (`20 ≤ tS`). -/
theorem fig8SmSer_unit_serNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : Unit → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 20 ≤ tS)
    (hc : BlockAt p o (fig8SmSer (ℓ := ℓ) (Pt := Pt) w .unit o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o
      (fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .unit) HB Hmax tS .unit P Extra
      (fun bs v => bs = BitCodec.encode v) := by
  refine serNatOKP_of_flatSer (spec := spec) hw .unit rfl (fun v _ => ?_) hc
  cases v
  have hc0 : flatTimeConst (Ty.unit (S := atomicSig ℓ Pt)) [] = 0 := rfl
  have hl0 : (((Ty.unit (S := atomicSig ℓ Pt)).bitCodec trivial).encode ()).length = 0 := rfl
  rw [hc0, hl0]
  omega

/-- Closed `SerNatOKP` for `fig8SmSer w .bool` (`142 ≤ tS`). -/
theorem fig8SmSer_bool_serNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : Bool → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 142 ≤ tS)
    (hc : BlockAt p o (fig8SmSer (ℓ := ℓ) (Pt := Pt) w .bool o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o
      (fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .bool) HB Hmax tS .bool P Extra
      (fun bs v => bs = BitCodec.encode v) := by
  refine serNatOKP_of_flatSer (spec := spec) hw .bool rfl (fun v _ => ?_) hc
  have hc0 : flatTimeConst (Ty.bool (S := atomicSig ℓ Pt)) [] = 13 := rfl
  have hl1 : (((Ty.bool (S := atomicSig ℓ Pt)).bitCodec trivial).encode v).length = 1 := by
    cases v <;> rfl
  rw [hc0, hl1]
  omega

private def sLayPtK {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 147
  | .opt t => sLayPtK t + 35
  | .prod t u => sLayPtK t + sLayPtK u + 12
  | .sum t u => sLayPtK t + sLayPtK u + 38
  | .list t => sLayPtK t + 47
  | .tbl _ => 0

private theorem layK_sLayPt_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layK (sLayPt ℓ Pt t h) = sLayPtK t
  | .unit, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .bool, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .nat, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, aFramePt, Option.getD, layK, Frame.size, sLayPtK]
  | .opt t, h, ha => by
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h ha]
  | .prod t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h.1 h1, layK_sLayPt_eq u h.2 h2]
  | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h.1 h1, layK_sLayPt_eq u h.2 h2]
  | .list t, h, ha => by
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h ha]
  | .tbl _, h, _ => h.elim


/-- **`fig8NativeRedCode`**: `SpkExtCode.nativeRC` with `+ 2 ^ 25` body-fuel slack in all three
phases so `SpqrChainV` (`≤ 2 ^ 23` bits) fits during `ChainLink`. -/
@[expose] def fig8NativeRedCode {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF : Nat) : RedCode :=
  nativeRC E EC R cc FB HB dst (xI + 2 ^ 25) (xS + 2 ^ 25) (xF + 2 ^ 25)


end ConcreteFig8CodecCode


/-! ## 4. `PCCaps`, `CodecSmall`, and `QueryW` / `QueryL` / `QueryR` Code-Size Caps -/

section CodeSizeAndQueryCaps

/-! ### 4.1 `PCCaps` for `initPCN`, `handlePCN`, `finishPCN`, and `nativeRC` -/

theorem initPCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {FB HB dst room xMax lB : Nat} {Xt At : Ty S} (hFB : FB ≤ N) (hHB : HB ≤ N) (hdst : dst ≤ N)
    (hend : 1 + cc.desLen Xt + 5 + lB + 7 + 2 + cc.serLen At ≤ N) :
    PCCaps N (cc.desLen Xt + cc.serLen At + 15) (initPCN cc FB HB dst room xMax lB Xt At) := by
  have hpre : SmallP N (initPCN cc FB HB dst room xMax lB Xt At).pre :=
    smallP_append.mpr ⟨sp_heapBase hHB,
      smallP_append.mpr ⟨hc.1 Xt 1 (by omega), sp_stStore hFB (by omega)⟩⟩
  have hsuf : SmallP N (initPCN cc FB HB dst room xMax lB Xt At).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 At _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [initPCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      pairLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [initPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem handlePCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {FB dst room xMax lB : Nat} {Qt Rt : Ty S} (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen Rt + 14) (handlePCN cc FB dst room xMax lB Qt Rt) := by
  have hpre : SmallP N (handlePCN cc FB dst room xMax lB Qt Rt).pre :=
    smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (handlePCN cc FB dst room xMax lB Qt Rt).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 Rt _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [handlePCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      pairLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [handlePCN, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem finishPCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {FB dst room xMax lB : Nat} {Bt Ot : Ty S} (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 10) (finishPCN cc FB dst room xMax lB Bt Ot) := by
  have hpre : SmallP N (finishPCN cc FB dst room xMax lB Bt Ot).pre :=
    smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (finishPCN cc FB dst room xMax lB Bt Ot).suf :=
    smallP_append.mpr ⟨sp_finLoad hdst,
      smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [finishPCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      finLoadCode, serPreCode, List.length_cons, List.length_nil]
    omega
  · simp only [finishPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Unified `hpre` discharge for `nativeRC` (matching `Fig8AstOps.sess_compileRedB_descBits_lt_two_pow_48`). -/
theorem nativeRC_pcCaps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {N cP : Nat} (hN : 15 ≤ N)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (hc : CodecSmall cc N)
    {FB HB dst xI xS xF : Nat} (hFB : FB ≤ N) (hHB : HB ≤ N) (hdst : dst ≤ N)
    (hcInit : cc.desLen rIn + cc.serLen aIn + 15 ≤ cP)
    (hcStep : cc.desLen Cd.Q + cc.serLen Cd.R + 14 ≤ cP)
    (hcFin : cc.desLen aOut + cc.serLen out + 10 ≤ cP)
    (heInit : 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2 + cc.serLen aIn ≤ N)
    (heStep : cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2 + cc.serLen Cd.R ≤ N)
    (heFin : cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2 + cc.serLen out ≤ N) :
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N := by
  intro rc pc hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact (initPCN_caps hN hc hFB hHB hdst heInit).mono hcInit
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · exact (handlePCN_caps hN hc hFB hdst heStep).mono hcStep
    · rcases List.mem_cons.mp hmem with rfl | hnil
      · exact (finishPCN_caps hN hc hFB hdst heFin).mono hcFin
      · exact (List.not_mem_nil hnil).elim

/-! ### 4.2 Pure `Nat` instruction-length functions (zero `.ok`-proof unfolding) -/

/-- Exact `ndesBase` instruction count on `(aFramePt ℓ Pt b).getD (.fixed 0)` (`77` for `.pbytes` /
`.bytes`, `33` for every fixed-width sort, independent of `ℓ` and `Pt`). -/
@[expose] def aSortDesLen : AtomicSort → Nat
  | .pbytes _ | .bytes _ => 77
  | _ => 33

/-- Exact `(ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) _).len` (`49` on `.nat`). -/
@[expose] def sLayPtPlainLen {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 17
  | .nat => 49
  | .base b => aSortDesLen b
  | .opt t => 16 + ((5 + (sLayPtPlainLen t + 2)) + 2 + 1)
  | .prod t u => 6 + (sLayPtPlainLen t + (1 + (sLayPtPlainLen u + 2)))
  | .sum t u => 16 + ((7 + (sLayPtPlainLen u + 2)) + 2 + (7 + (sLayPtPlainLen t + 2)))
  | .list t => 9 + (16 + ((15 + (sLayPtPlainLen t + (3 + 16)) + 2) + 3))
  | .tbl _ => 0

/-- Exact `(sLayPtCap w hw capNat t h).len` (`52` on `.nat`). -/
@[expose] def sLayPtCapLen {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 17
  | .nat => (48 + 3) + 1
  | .base b => aSortDesLen b
  | .opt t => 16 + ((5 + (sLayPtCapLen t + 2)) + 2 + 1)
  | .prod t u => 6 + (sLayPtCapLen t + (1 + (sLayPtCapLen u + 2)))
  | .sum t u => 16 + ((7 + (sLayPtCapLen u + 2)) + 2 + (7 + (sLayPtCapLen t + 2)))
  | .list t => 9 + (16 + ((15 + (sLayPtCapLen t + (3 + 16)) + 2) + 3))
  | .tbl _ => 0

@[expose] def navStepsLen : List Bool → Nat
  | [] => 0
  | false :: π => 1 + navStepsLen π
  | true :: π => 2 + navStepsLen π

@[expose] def navLen (π : List Bool) : Nat := 1 + navStepsLen π

private theorem flatMap_navStep_length : ∀ π : List Bool, (π.flatMap navStep).length = navStepsLen π
  | [] => rfl
  | false :: π => by
      simp only [List.flatMap_cons, navStep, List.singleton_append, List.length_cons,
        flatMap_navStep_length π, navStepsLen]
      omega
  | true :: π => by
      simp only [List.flatMap_cons, navStep, List.cons_append, List.nil_append, List.length_cons,
        flatMap_navStep_length π, navStepsLen]
      omega

theorem navCode_length (π : List Bool) : (navCode π).length = navLen π := by
  rw [navCode, List.length_cons, navSteps, flatMap_navStep_length π, navLen]
  omega

/-- Exact `(flatSer h13 t ht π).len` (independent of `w`, `h13`, and `SigCodec S`). -/
@[expose] def flatSerLen {S : Sig} : Ty S → List Bool → Nat
  | .unit, _ => 0
  | .bool, π => navLen π + 12
  | .nat, π => navLen π + 52
  | .base _, π => navLen π + 28
  | .opt t, π => navLen π + ((12 + flatSerLen t (π ++ [false])) + 2 + 12)
  | .prod t u, π => flatSerLen t (π ++ [false]) + flatSerLen u (π ++ [true])
  | .sum t u, π =>
      navLen π + (1 + ((12 + flatSerLen u (π ++ [true])) + 2 +
        (12 + flatSerLen t (π ++ [true]))))
  | .list _, _ | .tbl _, _ => 0

theorem ndes_sLayPt_len_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).len = sLayPtPlainLen t
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .base b, _ => by cases b <;> rfl
  | .opt t, h => by
      simp only [sLayPt, ndes, ndesOpt, sLayPtPlainLen, ndes_sLayPt_len_eq hw t h]
  | .prod t u, h => by
      simp only [sLayPt, ndes, ndesProd, sLayPtPlainLen, ndes_sLayPt_len_eq hw t h.1,
        ndes_sLayPt_len_eq hw u h.2]
  | .sum t u, h => by
      simp only [sLayPt, ndes, ndesSum, sLayPtPlainLen, ndes_sLayPt_len_eq hw t h.1,
        ndes_sLayPt_len_eq hw u h.2]
  | .list t, h => by
      simp only [sLayPt, ndes, ndesList, sLayPtPlainLen, ndes_sLayPt_len_eq hw t h]
  | .tbl _, h => h.elim

theorem sLayPtDesLen_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw t h = 8 + sLayPtPlainLen t + 1 := by
  simp only [sLayPtDesLen, ndes_sLayPt_len_eq hw t h]

theorem sLayPtCap_len_eq {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len = sLayPtCapLen t
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .base b, _ => by cases b <;> rfl
  | .opt t, h => by
      simp only [sLayPtCap, ndesOptCap, sLayPtCapLen, sLayPtCap_len_eq hw t h]
  | .prod t u, h => by
      simp only [sLayPtCap, ndesProdCap, sLayPtCapLen, sLayPtCap_len_eq hw t h.1,
        sLayPtCap_len_eq hw u h.2]
  | .sum t u, h => by
      simp only [sLayPtCap, ndesSumCap, sLayPtCapLen, sLayPtCap_len_eq hw t h.1,
        sLayPtCap_len_eq hw u h.2]
  | .list t, h => by
      simp only [sLayPtCap, ndesListCap, sLayPtCapLen, sLayPtCap_len_eq hw t h]
  | .tbl _, h => h.elim

theorem sLayPtDesLenCap_eq {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    sLayPtDesLenCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h = 8 + sLayPtCapLen t + 1 := by
  simp only [sLayPtDesLenCap, sLayPtCap_len_eq hw t h]

theorem flatSer_len_eq {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool),
      (flatSer (S := S) (w := w) h13 t ht π).len = flatSerLen t π
  | .unit, _, _ => rfl
  | .bool, _, π => by simp only [flatSer, nserBool, flatSerLen, navCode_length]
  | .nat, _, π => by simp only [flatSer, nserNat, flatSerLen, navCode_length]
  | .base _, _, π => by simp only [flatSer, nserBase, flatSerLen, navCode_length]
  | .opt t, ht, π => by
      simp only [flatSer, nserOpt, flatSerLen, navCode_length, flatSer_len_eq h13 t ht (π ++ [false])]
  | .prod t u, ht, π => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
      simp only [flatSer, nserProd, flatSerLen, flatSer_len_eq h13 t h1 (π ++ [false]),
        flatSer_len_eq h13 u h2 (π ++ [true])]
  | .sum t u, ht, π => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
      simp only [flatSer, nserSum, flatSerLen, navCode_length, flatSer_len_eq h13 t h1 (π ++ [true]),
        flatSer_len_eq h13 u h2 (π ++ [true])]
  | .list _, ht, _ | .tbl _, ht, _ => Bool.noConfusion ht

theorem prefixedFlatSer_len_eq {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (ht : tyFlat t = true) :
    (prefixedFlatSer (S := S) (w := w) h13 pre t ht).len =
      12 * pre.length + flatSerLen t [] := by
  simp only [prefixedFlatSer, nserPrefixed, flatSer_len_eq h13 t ht []]

/-- Uniform upper bound (`≤ 2200`) on `fig8SmDesLen` across all types `t`. -/
theorem fig8SmDesLen_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) :
    fig8SmDesLen (ℓ := ℓ) (Pt := Pt) w hw t ≤ 2200 := by
  match t with
  | .unit => show 14 ≤ 2200; omega
  | .bool => show 30 ≤ 2200; omega
  | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
      simp only [fig8SmDesLen, fig8SmQDesLen, phaseDesAssoc5Len, sLayPtDesLen_eq, sLayPtPlainLen,
        aSortDesLen]
      omega

/-- Uniform upper bound (`≤ 3600`) on `fig8SmDFDesLen` across all types `t`. -/
theorem fig8SmDFDesLen_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) :
    fig8SmDFDesLen (ℓ := ℓ) (Pt := Pt) w hw t ≤ 3600 := by
  match t with
  | .unit => show 14 ≤ 3600; omega
  | .bool => show 30 ≤ 3600; omega
  | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
      simp only [fig8SmDFDesLen, fig8SmDFQDesLen, phaseDesAssoc6Len, sLayPtDesLen_eq,
        sLayPtPlainLen, aSortDesLen]
      omega

/-- Uniform upper bound (`≤ 2000`) on `fig8SmSerLen` across all types `t`. -/
theorem fig8SmSerLen_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) :
    fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w t ≤ 2000 := by
  match t with
  | .unit => show 10 ≤ 2000; omega
  | .bool => show 23 ≤ 2000; omega
  | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
      dsimp only [fig8SmSerLen, fig8SmRSerLen, fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI,
        tser4Opt, fig8StSer, tser4Prod, fig8StTailSer, tser4TblPrefixRest, optRecvSer, tserOpt,
        fsRecvStTSer, tserProd, tserList, flatNSer, flatSer, nserOpt, nserProd, nserSum,
        nserBase, nserBool, nserNat, nserUnit]
      simp only [navCode_length, navLen, navStepsLen, List.cons_append, List.nil_append]
      omega

/-! ### 4.3 `SmallP N` primitives and `CodecSmall N` for `fig8SmCodecCode` & `fig8SmDFCodecCode` -/

private theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs}
    {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

private theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs}
    {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

private theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | false :: π => by
      change SmallP N (navStep false ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩
  | true :: π => by
      change SmallP N (navStep true ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩

private theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) :=
  ⟨trivial, sp_navSteps N π⟩

private theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

private theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;>
    { simp [putBit, iteC, SmallP, SmallF] at ho ⊢
      omega }

private theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) :=
  ⟨trivial, sp_putBit rC lenR false (by simpa using ho)⟩

private theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho
      simp only [wrConstSeq, smallP_append]
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

private theorem sp_wrBlob {N o : Nat} (lenR : Fin numRegs) (ho : o + 27 ≤ N) :
    SmallP N (wrBlob lenR o) := by
  unfold wrBlob
  simp only [smallP_append]
  refine ⟨⟨by simp [SmallP, SmallF], by simp [blobLen, SmallP, SmallF]⟩, ?_⟩
  refine sp_loopC (lB := 21) (by simp [putBit_length, blobLen]) (by omega) ?_
  simp only [smallP_append]
  exact ⟨⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega)⟩,
    by simp [blobLen, SmallP, SmallF]⟩

private theorem sp_wrNat {N o : Nat} (lenR : Fin numRegs) (ho : o + 51 ≤ N) :
    SmallP N (wrNat lenR o) := by
  unfold wrNat
  dsimp only
  simp only [smallP_append]
  refine ⟨?_, ?_, ?_⟩
  · refine sp_loopC (lB := 25) (by simp [wrConst_length, putBit_length]) (by omega) ?_
    simp only [smallP_append]
    refine ⟨⟨sp_wrConst lenR true (by omega), ?_⟩, by simp [SmallP, SmallF]⟩
    exact ⟨trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  · exact sp_wrConst lenR false (by simp [wrConst_length, putBit_length]; omega)
  · exact sp_wrConst lenR false (by simp [wrConst_length, putBit_length]; omega)

private theorem sp_nwSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]
  omega

private theorem sp_rdFix {N k o : Nat} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := by
  unfold rdFix
  simp only [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_loopC (lB := 11) (by simp) (by omega) ?_
  simp only [smallP_append]
  exact ⟨sp_rdBit N rC rSB, by simp [SmallP, SmallF]⟩

private theorem sp_cpN {N o : Nat} (ho : o + 23 ≤ N) : SmallP N (cpN o) := by
  unfold cpN
  refine sp_loopC (lB := 21) (by simp [cpBit_length]) (by omega) ?_
  simp only [smallP_append, cpBit]
  exact ⟨⟨sp_rdBit N rC rSB, sp_putBit regHp rI true (by simpa using by omega)⟩,
    by simp [SmallP, SmallF]⟩

private theorem sp_rdBase_fixed {N k o : Nat} (hk : k ≤ N) (ho : o + 32 ≤ N) :
    SmallP N (rdBase (.fixed k) o) := by
  unfold rdBase cpFrame
  refine ⟨by simp [SmallF], ?_⟩
  rw [smallP_append]
  exact ⟨⟨by simp [SmallF]; exact hk, sp_cpN (by omega)⟩, by simp [baseFin, SmallP, SmallF]⟩

private theorem sp_rdBase_listFixed8 {N o : Nat} (h8 : 8 ≤ N) (ho : o + 76 ≤ N) :
    SmallP N (rdBase (.listFixed 8) o) := by
  have hflag : ∀ o', o' + 21 ≤ N →
      SmallP N (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))) := by
    intro o' ho'
    rw [smallP_append]
    exact ⟨sp_rdBit N rC rSB, trivial, sp_putBit regHp rI true (by simpa using by omega)⟩
  have hflL : ∀ o', (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))).length = 21 := by
    intro o'; simp [putD, putBit_length]
  unfold rdBase cpFrame
  dsimp only
  refine ⟨by simp [SmallF], ?_⟩
  rw [smallP_append]
  refine ⟨?_, by simp [baseFin, SmallP, SmallF]⟩
  rw [smallP_append]
  refine ⟨hflag (o + 1) (by omega), ?_⟩
  rw [hflL (o + 1)]
  refine sp_loopC (lB := 45)
    (by simp [cpN_length, putD, putBit_length]) (by omega) ?_
  rw [smallP_append]
  refine ⟨⟨by simp [SmallF]; omega, sp_cpN (by omega)⟩, ?_⟩
  rw [cpN_length]
  exact hflag _ (by omega)

private theorem sp_rdNat {N o : Nat} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := by
  unfold rdNat
  simp only [smallP_append]
  refine ⟨⟨⟨by simp [maxCode, SmallP, SmallF], by simp [SmallP, SmallF]⟩, sp_rdBit N rC rSB⟩,
    ?_, sp_rdBit N rC rSB⟩
  refine sp_loopC (lB := 24) (rdNatBody_length _) (by omega) ?_
  unfold rdNatBody
  simp only [smallP_append]
  refine ⟨sp_rdBit N rC rSB, ?_, trivial, sp_rdBit N rC rSB⟩
  refine sp_iteC (lE := 3) (lT := 2) (by simp [iteC]) rfl (by omega) ?_
    (by simp [SmallP, SmallF])
  exact sp_iteC (lE := 1) (lT := 0) rfl rfl (by omega) (by simp [SmallP, SmallF]) trivial

private theorem sp_clampRegCode {N capNat : Nat} (hc : capNat ≤ N) :
    SmallP N (clampRegCode capNat) := by
  simp only [clampRegCode, SmallP, SmallF, and_true]
  exact hc

private theorem sp_sLayPt_base {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (b : AtomicSort) (o : Nat)
    (ho : o + (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.base b) trivial)
      (sLayPt_layW w (.base b) trivial)).len ≤ N) :
    SmallP N ((ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.base b) trivial)
      (sLayPt_layW w (.base b) trivial)).code o) := by
  rw [ndes_sLayPt_len_eq hw (.base b) trivial] at ho
  cases b <;> simp only [sLayPtPlainLen, aSortDesLen] at ho
  all_goals
    simp only [sLayPt, aFramePt, Option.getD, ndes, ndesBase, smallP_append]
    refine ⟨?_, by simp [SmallP, SmallF]⟩
    first
      | exact sp_rdBase_listFixed8 (by omega) (by omega)
      | exact sp_rdBase_fixed (by omega) (by omega)

theorem sp_sLayPt_ndes {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat),
      o + (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).len ≤ N →
      SmallP N ((ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).code o)
  | .unit, _, _, _ => by simp [sLayPt, ndes, ndesUnit, SmallP, SmallF]
  | .bool, _, o, ho => by
      simp only [sLayPt, ndes, ndesBool, smallP_append] at ho ⊢
      exact ⟨sp_rdFix (by omega) (by omega), by simp [SmallP, SmallF]⟩
  | .nat, _, o, ho => by
      simp only [sLayPt, ndes, ndesNat, smallP_append] at ho ⊢
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF]⟩
  | .base b, _, o, ho => sp_sLayPt_base hw h512 hPtN hℓN b o ho
  | .opt t, h, o, ho => by
      set A := ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)
      have hAlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).len = A.len := rfl
      have hlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.opt t) h)
          (sLayPt_layW w (.opt t) h)).len = 16 + ((5 + (A.len + 2)) + 2 + 1) := rfl
      rw [hlen] at ho
      show SmallP N (ndesOptCode A o)
      unfold ndesOptCode
      rw [smallP_append]
      refine ⟨sp_rdFix (by omega) (by omega), ?_⟩
      refine sp_iteC (lE := 5 + (A.len + 2)) (lT := 1)
        (by simp [desOptArmP, desRestoreR, A.code_length]; omega) rfl (by omega) ?_
        (by simp [SmallP, SmallF])
      simp only [smallP_append]
      exact ⟨by simp [desOptArmP, SmallP, SmallF],
        sp_sLayPt_ndes hw h512 hPtN hℓN t h _ (by rw [hAlen]; omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | .prod t u, h, o, ho => by
      set A := ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h.1) (sLayPt_layW w t h.1)
      set B := ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt u h.2) (sLayPt_layW w u h.2)
      have hAlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h.1) (sLayPt_layW w t h.1)).len = A.len :=
        rfl
      have hBlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt u h.2) (sLayPt_layW w u h.2)).len = B.len :=
        rfl
      have hlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.prod t u) h)
          (sLayPt_layW w (.prod t u) h)).len = 6 + (A.len + (1 + (B.len + 2))) := rfl
      rw [hlen] at ho
      show SmallP N (desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++
        (B.code (o + 6 + A.len + 1) ++ desRestoreR))))
      simp only [smallP_append]
      exact ⟨by simp [desProdP1, SmallP, SmallF],
        sp_sLayPt_ndes hw h512 hPtN hℓN t h.1 _ (by rw [hAlen]; omega),
        by simp [desProdP2, SmallP, SmallF],
        sp_sLayPt_ndes hw h512 hPtN hℓN u h.2 _ (by rw [hBlen]; omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | .sum t u, h, o, ho => by
      set A := ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h.1) (sLayPt_layW w t h.1)
      set B := ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt u h.2) (sLayPt_layW w u h.2)
      have hAlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h.1) (sLayPt_layW w t h.1)).len = A.len :=
        rfl
      have hBlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt u h.2) (sLayPt_layW w u h.2)).len = B.len :=
        rfl
      have hlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.sum t u) h)
          (sLayPt_layW w (.sum t u) h)).len =
          16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))) := rfl
      rw [hlen] at ho
      show SmallP N (ndesSumCode A B o)
      unfold ndesSumCode
      rw [smallP_append]
      refine ⟨sp_rdFix (by omega) (by omega), ?_⟩
      refine sp_iteC (lE := 7 + (B.len + 2)) (lT := 7 + (A.len + 2))
        (by simp [desSumArmP, desRestoreR, B.code_length]; omega)
        (by simp [desSumArmP, desRestoreR, A.code_length]; omega) (by omega) ?_ ?_
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_sLayPt_ndes hw h512 hPtN hℓN u h.2 _ (by rw [hBlen]; omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_sLayPt_ndes hw h512 hPtN hℓN t h.1 _ (by rw [hAlen]; omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
  | .list t, h, o, ho => by
      set A := ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)
      have hAlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).len = A.len := rfl
      have hlen : (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.list t) h)
          (sLayPt_layW w (.list t) h)).len = 9 + (16 + ((15 + (A.len + (3 + 16)) + 2) + 3)) := rfl
      rw [hlen] at ho
      show SmallP N (ndesListCode A o)
      unfold ndesListCode
      simp only [smallP_append]
      refine ⟨by simp [nlPre, SmallP, SmallF], sp_rdFix (by omega) (by omega),
        ⟨by simp [SmallF]; omega, ?_⟩⟩
      simp only [smallP_append]
      exact ⟨by simp [nlB1, SmallP, SmallF],
        sp_sLayPt_ndes hw h512 hPtN hℓN t h _ (by rw [hAlen]; omega),
        by simp [nlB2, SmallP, SmallF],
        sp_rdFix (by omega) (by omega),
        ⟨by simp [SmallF]; omega, by simp [nlB2, SmallP, SmallF]⟩⟩
  | .tbl _, h, _, _ => h.elim

theorem sp_sLayPtDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat)
    (ho : o + sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw t h ≤ N) :
    SmallP N (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) := by
  unfold sLayPtDesCode nwCode
  simp only [sLayPtDesLen] at ho
  simp only [smallP_append]
  refine ⟨by simp [nwP, SmallP, SmallF]; omega,
    sp_sLayPt_ndes hw h512 hPtN hℓN t h (o + 8) (by omega),
    by simp [SmallP, SmallF]⟩

theorem sp_sLayPtCap {ℓ w capNat N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcapNat : capNat ≤ N) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat),
      o + (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len ≤ N →
      SmallP N ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code o)
  | .unit, _, _, _ => by simp [sLayPtCap, NDesCap.ofNDesI, sLayPt, ndes, ndesUnit, SmallP, SmallF]
  | .bool, _, o, ho => by
      simp only [sLayPtCap, NDesCap.ofNDesI, sLayPt, ndes, ndesBool, smallP_append] at ho ⊢
      exact ⟨sp_rdFix (by omega) (by omega), by simp [SmallP, SmallF]⟩
  | .base b, _, o, ho => sp_sLayPt_base hw h512 hPtN hℓN b o ho
  | .nat, _, o, ho => by
      simp only [sLayPtCap, ndesNatCap, smallP_append] at ho ⊢
      exact ⟨⟨sp_rdNat (by omega), sp_clampRegCode hcapNat⟩, by simp [SmallP, SmallF]⟩
  | .opt t, h, o, ho => by
      set A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h
      have hAlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len = A.len := rfl
      have hlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat (.opt t) h).len =
          16 + ((5 + (A.len + 2)) + 2 + 1) := rfl
      rw [hlen] at ho
      show SmallP N (rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
        (fun o' => desOptArmP ++ (A.code (o' + 5) ++ desRestoreR))
        (fun _ => [.store rR rZ]))
      rw [smallP_append]
      refine ⟨sp_rdFix (by omega) (by omega), ?_⟩
      refine sp_iteC (lE := 5 + (A.len + 2)) (lT := 1)
        (by simp [desOptArmP, desRestoreR, A.code_length]; omega) rfl (by omega) ?_
        (by simp [SmallP, SmallF])
      simp only [smallP_append]
      exact ⟨by simp [desOptArmP, SmallP, SmallF],
        sp_sLayPtCap hw h512 hPtN hℓN hcapNat t h _ (by rw [hAlen]; omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | .prod t u, h, o, ho => by
      set A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      set B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      have hAlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1).len = A.len := rfl
      have hBlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2).len = B.len := rfl
      have hlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat (.prod t u) h).len =
          6 + (A.len + (1 + (B.len + 2))) := rfl
      rw [hlen] at ho
      show SmallP N (desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++
        (B.code (o + 6 + A.len + 1) ++ desRestoreR))))
      simp only [smallP_append]
      exact ⟨by simp [desProdP1, SmallP, SmallF],
        sp_sLayPtCap hw h512 hPtN hℓN hcapNat t h.1 _ (by rw [hAlen]; omega),
        by simp [desProdP2, SmallP, SmallF],
        sp_sLayPtCap hw h512 hPtN hℓN hcapNat u h.2 _ (by rw [hBlen]; omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | .sum t u, h, o, ho => by
      set A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      set B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      have hAlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1).len = A.len := rfl
      have hBlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2).len = B.len := rfl
      have hlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat (.sum t u) h).len =
          16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))) := rfl
      rw [hlen] at ho
      show SmallP N (rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
        (fun o' => desSumArmP rONE ++ (B.code (o' + 7) ++ desRestoreR))
        (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR)))
      rw [smallP_append]
      refine ⟨sp_rdFix (by omega) (by omega), ?_⟩
      refine sp_iteC (lE := 7 + (B.len + 2)) (lT := 7 + (A.len + 2))
        (by simp [desSumArmP, desRestoreR, B.code_length]; omega)
        (by simp [desSumArmP, desRestoreR, A.code_length]; omega) (by omega) ?_ ?_
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_sLayPtCap hw h512 hPtN hℓN hcapNat u h.2 _ (by rw [hBlen]; omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_sLayPtCap hw h512 hPtN hℓN hcapNat t h.1 _ (by rw [hAlen]; omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
  | .list t, h, o, ho => by
      set A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h
      have hAlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len = A.len := rfl
      have hlen : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat (.list t) h).len =
          9 + (16 + ((15 + (A.len + (3 + 16)) + 2) + 3)) := rfl
      rw [hlen] at ho
      show SmallP N ((ndesListCap A).code o)
      unfold ndesListCap
      simp only [smallP_append]
      refine ⟨by simp [nlPre, SmallP, SmallF], sp_rdFix (by omega) (by omega),
        ⟨by simp [SmallF]; omega, ?_⟩⟩
      simp only [smallP_append]
      exact ⟨by simp [nlB1, SmallP, SmallF],
        sp_sLayPtCap hw h512 hPtN hℓN hcapNat t h _ (by rw [hAlen]; omega),
        by simp [nlB2, SmallP, SmallF],
        sp_rdFix (by omega) (by omega),
        ⟨by simp [SmallF]; omega, by simp [nlB2, SmallP, SmallF]⟩⟩
  | .tbl _, h, _, _ => h.elim

theorem sp_sLayPtDesCodeCap {ℓ w capNat N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapNat : capNat ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat)
    (ho : o + sLayPtDesLenCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h ≤ N) :
    SmallP N (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h o) := by
  unfold sLayPtDesCodeCap
  simp only [sLayPtDesLenCap] at ho
  simp only [smallP_append]
  exact ⟨by simp [nwP, SmallP, SmallF]; omega,
    sp_sLayPtCap hw h512 hPtN hℓN hcapNat t h (o + 8) (by omega),
    by simp [SmallP, SmallF]⟩

private theorem sp_assocSumCode {N o : Nat} (h1 : 1 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (assocSumCode o) := by
  unfold assocSumCode
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_iteC (lE := 5) (lT := 16) rfl (by simp [assocSumInlArm, assocSumInlInrArm, iteC])
    (by omega) (by simp [assocSumInrArm, SmallP, SmallF]) ?_
  unfold assocSumInlArm
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF], ?_⟩
  exact sp_iteC (lE := 11) (lT := 0) rfl rfl (by omega)
    (by simp [assocSumInlInrArm, SmallP, SmallF]) trivial

private theorem sp_assoc5Code {N o : Nat} (h1 : 1 ≤ N) (ho : o + 78 ≤ N) :
    SmallP N (assoc5Code o) := by
  unfold assoc5Code
  simp only [smallP_append]
  exact ⟨sp_assocSumCode h1 (by omega), sp_assocSumCode h1 (by omega),
    sp_assocSumCode h1 (by omega)⟩

private theorem sp_assoc6Code {N o : Nat} (h1 : 1 ≤ N) (ho : o + 104 ≤ N) :
    SmallP N (assoc6Code o) := by
  unfold assoc6Code
  simp only [smallP_append]
  exact ⟨sp_assocSumCode h1 (by omega), sp_assocSumCode h1 (by omega),
    sp_assocSumCode h1 (by omega), sp_assocSumCode h1 (by omega)⟩

theorem sp_phaseDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat)
    (ho : o + phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw t h ≤ N) :
    SmallP N (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) := by
  unfold phaseDesCode
  simp only [phaseDesLen] at ho
  simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw hwN h512 hPtN hℓN t h (o + 4) (by omega)⟩

theorem sp_fig8SmQDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (o : Nat)
    (ho : o + fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw ≤ N) :
    SmallP N (fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw o) := by
  unfold fig8SmQDesCode phaseDesAssoc5Code
  simp only [fig8SmQDesLen, phaseDesAssoc5Len] at ho
  simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw hwN h512 hPtN hℓN _ _ (o + 4) (by omega),
    sp_assoc5Code (by omega) (by omega)⟩

theorem sp_fig8SmDFQDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (o : Nat)
    (ho : o + fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw ≤ N) :
    SmallP N (fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw o) := by
  unfold fig8SmDFQDesCode phaseDesAssoc6Code
  simp only [fig8SmDFQDesLen, phaseDesAssoc6Len] at ho
  simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw hwN h512 hPtN hℓN _ _ (o + 4) (by omega),
    sp_assoc6Code (by omega) (by omega)⟩

theorem sp_flatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : Nat),
      o + (flatSer (S := S) (w := w) h13 t ht π).len ≤ N →
      SmallP N ((flatSer (S := S) (w := w) h13 t ht π).code o)
  | .unit, _, _, _, _ => trivial
  | .bool, _, π, o, ho => by
      simp only [flatSer, nserBool, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | .nat, _, π, o, ho => by
      simp only [flatSer, nserNat, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | .base _, _, π, o, ho => by
      simp only [flatSer, nserBase, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | .opt t, ht, π, o, ho => by
      set A := flatSer (S := S) (w := w) h13 t ht (π ++ [false])
      have hAlen : (flatSer (S := S) (w := w) h13 t ht (π ++ [false])).len = A.len := rfl
      have hlen : (flatSer (S := S) (w := w) h13 (.opt t) ht π).len =
          (navCode π).length + ((12 + A.len) + 2 + 12) := rfl
      rw [hlen] at ho
      show SmallP N (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
        (fun o' => wrConst lenR true o' ++ A.code (o' + 12))
        (fun o' => wrConst lenR false o'))
      rw [smallP_append]
      refine ⟨sp_navCode N π, ?_⟩
      refine sp_iteC (lE := 12 + A.len) (lT := 12)
        (by simp [wrConst_length, A.code_length]) (wrConst_length _ _ _) (by omega) ?_
        (sp_wrConst lenR false (by omega))
      rw [smallP_append]
      exact ⟨sp_wrConst lenR true (by omega),
        sp_flatSer h13 t ht (π ++ [false]) _ (by rw [hAlen]; omega)⟩
  | .prod t u, ht, π, o, ho => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
      set A := flatSer (S := S) (w := w) h13 t h1 (π ++ [false])
      set B := flatSer (S := S) (w := w) h13 u h2 (π ++ [true])
      have hAlen : (flatSer (S := S) (w := w) h13 t h1 (π ++ [false])).len = A.len := rfl
      have hBlen : (flatSer (S := S) (w := w) h13 u h2 (π ++ [true])).len = B.len := rfl
      have hlen : (flatSer (S := S) (w := w) h13 (.prod t u) ht π).len = A.len + B.len := rfl
      rw [hlen] at ho
      show SmallP N (A.code o ++ B.code (o + A.len))
      rw [smallP_append]
      exact ⟨sp_flatSer h13 t h1 (π ++ [false]) o (by rw [hAlen]; omega),
        sp_flatSer h13 u h2 (π ++ [true]) (o + A.len) (by rw [hBlen]; omega)⟩
  | .sum t u, ht, π, o, ho => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
      set A := flatSer (S := S) (w := w) h13 t h1 (π ++ [true])
      set B := flatSer (S := S) (w := w) h13 u h2 (π ++ [true])
      have hAlen : (flatSer (S := S) (w := w) h13 t h1 (π ++ [true])).len = A.len := rfl
      have hBlen : (flatSer (S := S) (w := w) h13 u h2 (π ++ [true])).len = B.len := rfl
      have hlen : (flatSer (S := S) (w := w) h13 (.sum t u) ht π).len =
          (navCode π).length + (1 + ((12 + B.len) + 2 + (12 + A.len))) := rfl
      rw [hlen] at ho
      show SmallP N (navCode π ++ (RAMInstr.load rT rX ::
        iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
          (fun o' => wrConst lenR false o' ++ A.code (o' + 12))))
      rw [smallP_append]
      refine ⟨sp_navCode N π, trivial, ?_⟩
      refine sp_iteC (lE := 12 + B.len) (lT := 12 + A.len)
        (by simp [wrConst_length, B.code_length]) (by simp [wrConst_length, A.code_length])
        (by omega) ?_ ?_
      · rw [smallP_append]
        exact ⟨sp_wrConst lenR true (by omega),
          sp_flatSer h13 u h2 (π ++ [true]) _ (by rw [hBlen]; omega)⟩
      · rw [smallP_append]
        exact ⟨sp_wrConst lenR false (by omega),
          sp_flatSer h13 t h1 (π ++ [true]) _ (by rw [hAlen]; omega)⟩
  | .list _, ht, _, _, _ | .tbl _, ht, _, _, _ => Bool.noConfusion ht

theorem sp_prefixedFlatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (ht : tyFlat t = true) (o : Nat)
    (ho : o + (prefixedFlatSer (S := S) (w := w) h13 pre t ht).len ≤ N) :
    SmallP N ((prefixedFlatSer (S := S) (w := w) h13 pre t ht).code o) := by
  unfold prefixedFlatSer nserPrefixed
  simp only [prefixedFlatSer, nserPrefixed] at ho
  rw [smallP_append]
  exact ⟨sp_wrConstSeq lenR pre o (by omega), sp_flatSer h13 t ht [] _ (by omega)⟩

private theorem sp_tblLookupCode {N o : Nat} (ho : o + 17 ≤ N) :
    SmallP N (tblLookupCode o) := by
  unfold tblLookupCode
  simp only [smallP_append]
  refine ⟨by simp [tblLookupPre, SmallP, SmallF], ?_, by simp [tblLookupFin, SmallP, SmallF]⟩
  exact sp_loopC (lB := 7) rfl (by omega) (by simp [tblTrieStep, SmallP, SmallF])

private theorem sp_tserProd {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserProd h13 A B).len ≤ N) :
    SmallP N ((tserProd h13 A B).code o) := by
  simp only [tserProd] at ho ⊢
  rw [smallP_append]
  exact ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem sp_tserOpt {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [false]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserOpt h13 A).len ≤ N) :
    SmallP N ((tserOpt h13 A).code o) := by
  simp only [tserOpt] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, ?_⟩
  refine sp_iteC (lE := 12 + A.len) (lT := 12)
    (by simp [wrConst_length, A.code_length]) (wrConst_length _ _ _) (by omega) ?_
    (sp_wrConst lenR false (by omega))
  rw [smallP_append]
  exact ⟨sp_wrConst lenR true (by omega), hA _ (by omega)⟩

private theorem sp_tserList {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false])
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool)
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserList A hA_noRI π).len ≤ N) :
    SmallP N ((tserList A hA_noRI π).code o) := by
  simp only [tserList] at ho ⊢
  simp only [smallP_append]
  refine ⟨sp_navCode N π, by simp [tserListPre, SmallP, SmallF], ?_,
    sp_wrConst regQ false (by omega)⟩
  refine sp_loopC (lB := 12 + A.len + 3)
    (by simp [tserListStep, wrConst_length, A.code_length]; omega) (by omega) ?_
  unfold tserListStep
  simp only [smallP_append]
  exact ⟨sp_wrConst regQ true (by omega), hA _ (by omega), by simp [SmallP, SmallF]⟩

private theorem sp_optRecvSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (o : Nat) (ho : o + (optRecvSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((optRecvSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserOpt regQ_ge13 _
    (sp_tserProd regQ_ge13 _ _
      (sp_flatSer regQ_ge13 BV256 rfl _)
      (sp_tserProd regQ_ge13 _ _
        (sp_flatSer regQ_ge13 .nat rfl _)
        (sp_tserList _ _ _ (sp_flatSer regQ_ge13 (.prod .nat BV256) rfl [false]))))
    o ho

private theorem sp_tser4Prod {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSer4 w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tser4Prod h13 A B).len ≤ N) :
    SmallP N ((tser4Prod h13 A B).code o) := by
  simp only [tser4Prod] at ho ⊢
  rw [smallP_append]
  exact ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem sp_tser4Opt {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSer4 w enc lenR t (π ++ [false]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tser4Opt h13 A).len ≤ N) :
    SmallP N ((tser4Opt h13 A).code o) := by
  simp only [tser4Opt] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, ?_⟩
  refine sp_iteC (lE := 12 + A.len) (lT := 12)
    (by simp [wrConst_length, A.code_length]) (wrConst_length _ _ _) (by omega) ?_
    (sp_wrConst lenR false (by omega))
  rw [smallP_append]
  exact ⟨sp_wrConst lenR true (by omega), hA _ (by omega)⟩

private theorem sp_tser4UntaggedSum {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSer4 w enc lenR t (π ++ [true])) (B : TSer4 w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tser4UntaggedSum h13 A B).len ≤ N) :
    SmallP N ((tser4UntaggedSum h13 A B).code o) := by
  simp only [tser4UntaggedSum] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, trivial, ?_⟩
  exact sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
    (hB _ (by omega)) (hA _ (by omega))

private theorem sp_fig8StTailSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fig8StTailSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fig8StTailSer (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  simp only [fig8StTailSer, tser4TblPrefixRest, flatNSer] at ho ⊢
  simp only [smallP_append]
  refine ⟨sp_navCode N π, by simp [fig8TailSetup, SmallP, SmallF], ?_,
    sp_wrConst regQ false (by omega), by simp [SmallP, SmallF],
    sp_flatSer regQ_ge13 (fig8StRestT ℓ Pt) rfl [] _ (by omega)⟩
  refine sp_loopC (lB := 42 + (optRecvSer (ℓ := ℓ) (Pt := Pt) w).len)
    (tblPrefixStep_length _ _) (by omega) ?_
  unfold tblPrefixStep
  simp only [smallP_append]
  exact ⟨sp_wrConst regQ true (by omega), by simp [fig8TblLoadIdx, SmallP, SmallF],
    sp_tblLookupCode (by omega), sp_optRecvSer _ (by omega),
    by simp [fig8TblStepPost, SmallP, SmallF]⟩

private theorem sp_flatNSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) (o : Nat)
    (ho : o + (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len ≤ N) :
    SmallP N ((flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).code o) :=
  sp_flatSer regQ_ge13 t ht π o ho

theorem sp_fig8SmRSerCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (h1 : 1 ≤ N) (hwN : w ≤ N) (o : Nat)
    (ho : o + fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w ≤ N) :
    SmallP N (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o) := by
  unfold fig8SmRSerCode nwTSer4Code
  simp only [fig8SmRSerLen, fig8SmRTSer, fig8StSer] at ho
  dsimp only [fig8SmRTSer, fig8StSer]
  simp only [smallP_append]
  refine ⟨by simp [fig8SerShiftPre, SmallP, SmallF]; omega,
    by simp [nwSerPre, SmallP, SmallF]; omega, ?_⟩
  refine sp_tser4UntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt fig8CtT) (rfl : tyFlat _ = true) [true]) ?_ (o + 11) (by omega)
  intro o1 ho1
  refine sp_tser4UntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt (smRrT (.prod lpubT PlainT))) (rfl : tyFlat _ = true) ([true] ++ [true]))
    ?_ o1 ho1
  intro o2 ho2
  refine sp_tser4Opt regQ_ge13 _ ?_ o2 ho2
  intro o3 ho3
  refine sp_tser4Prod regQ_ge13 _ _ (sp_flatNSer .bool (rfl : tyFlat _ = true) _) ?_ o3 ho3
  intro o4 ho4
  refine sp_tser4Prod regQ_ge13 _ _ (sp_flatNSer BV256 (rfl : tyFlat _ = true) _) ?_ o4 ho4
  intro o5 ho5
  exact sp_tser4Prod regQ_ge13 _ _ (sp_flatNSer (.opt fsSendStT) (rfl : tyFlat _ = true) _)
    (sp_fig8StTailSer _) o5 ho5

/-- **`CodecSmall N` for `fig8SmCodecCode`** (`w ≤ N`, `512 ≤ N`, `ptBitsOf Pt ≤ N`, `8 * ℓ ≤ N`). -/
theorem fig8SmCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · match t with
    | .unit | .bool => exact sp_phaseDesCode hw hwN h512 hPtN hℓN _ _ o ho
    | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
        exact sp_fig8SmQDesCode hw hwN h512 hPtN hℓN o ho
  · match t with
    | .unit | .bool =>
        exact sp_nwSerCode _ regX o (by omega) hwN ho (sp_flatSer regLen_ge13 _ rfl [] _ (by
          dsimp only [fig8SmCodecCode, fig8SmSerLen] at ho; omega))
    | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
        exact sp_fig8SmRSerCode (by omega) hwN o ho

/-- **`CodecSmall N` for `fig8SmDFCodecCode`** (`w ≤ N`, `512 ≤ N`, `ptBitsOf Pt ≤ N`, `8 * ℓ ≤ N`). -/
theorem fig8SmDFCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · match t with
    | .unit | .bool => exact sp_phaseDesCode hw hwN h512 hPtN hℓN _ _ o ho
    | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
        exact sp_fig8SmDFQDesCode hw hwN h512 hPtN hℓN o ho
  · match t with
    | .unit | .bool =>
        exact sp_nwSerCode _ regX o (by omega) hwN ho (sp_flatSer regLen_ge13 _ rfl [] _ (by
          dsimp only [fig8SmDFCodecCode, fig8SmSerLen] at ho; omega))
    | .nat | .base _ | .opt _ | .prod _ _ | .sum _ _ | .list _ | .tbl _ =>
        exact sp_fig8SmRSerCode (by omega) hwN o ho

/-! ### 4.4 `SmallP N` on `crPostExpr`, `primW_codeQueryNPost`, and `QueryW` / `QueryL` / `QueryR` -/

/-- Syntactic small-constant predicate for the fragment of `Expr (emptyOps S)` used by `crPostExpr`. -/
private abbrev CrExprSmallN {S : Sig} (N : Nat) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr (emptyOps S) Γ t → Prop
  | _, _, .var _ | _, _, .none => True
  | _, _, .nat n => n ≤ N
  | _, _, .fst a | _, _, .snd a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      CrExprSmallN N a
  | _, _, .add a b | _, _, .sub a b | _, _, .pair a b | _, _, .take a b | _, _, .letE a b =>
      CrExprSmallN N a ∧ CrExprSmallN N b
  | _, _, .caseOpt c a b | _, _, .tset c a b =>
      CrExprSmallN N c ∧ CrExprSmallN N a ∧ CrExprSmallN N b
  | _, _, .foldrB K l z f =>
      K ≤ N ∧ CrExprSmallN N l ∧ CrExprSmallN N z ∧ CrExprSmallN N f
  | _, _, _ => False

private theorem sp_foldrEntry {N K dst : Nat} (h1 : 1 ≤ N) (hd : dst ≤ N) (hK : K ≤ N) :
    SmallP N (foldrEntry K dst) := by
  simp only [foldrEntry, SmallP, SmallF, true_and, and_true]
  exact ⟨hd, h1, hK⟩

private theorem sp_foldrPost {N dst : Nat} (h1 : 1 ≤ N) (hd : dst ≤ N) :
    SmallP N (foldrPost dst) := by
  simp only [foldrPost, SmallP, SmallF, true_and, and_true]
  exact ⟨hd, h1⟩

private theorem sp_compileExpr_cr {S : Sig} {w N : Nat} (h15 : 15 ≤ N) (hwN : w ≤ N) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr (emptyOps S) Γ t),
      CrExprSmallN N e →
      ∀ (offs : Slots) (dst o : Nat),
        (∀ k ∈ offs, k ≤ N) →
        dst + exprReq (loopBase (emptyOps S)) e ≤ N →
        o + exprLen (loopBase (emptyOps S)) e ≤ N →
        (compileExpr w (loopBase (emptyOps S)) e offs dst o).length =
          exprLen (loopBase (emptyOps S)) e ∧
        SmallP N (compileExpr w (loopBase (emptyOps S)) e offs dst o)
  | _, _, .var v, _, offs, dst, _, ho, hd, _ =>
      ⟨copyFin_length _ _, sp_copyFin (by simp only [exprReq] at hd; omega) (varSlot_le offs v ho)⟩
  | _, _, .none, _, _, dst, _, _, hd, _ =>
      ⟨rfl, sp_constFin (by simp only [exprReq] at hd; omega) (Nat.zero_le N)⟩
  | _, _, .nat n, hn, _, dst, _, _, hd, _ =>
      ⟨rfl, sp_constFin (by simp only [exprReq] at hd; omega) hn⟩
  | _, _, .fst a, ha, offs, dst, o, ho, hd, hl => by
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hL, hS⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeUn, projFin, hL],
        smallP_append.mpr ⟨hS, sp_projFin (by omega) (by decide)⟩⟩
  | _, _, .snd a, ha, offs, dst, o, ho, hd, hl => by
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hL, hS⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeUn, projFin, hL],
        smallP_append.mpr ⟨hS, sp_projFin (by omega) (by decide)⟩⟩
  | _, _, .some a, ha, offs, dst, o, ho, hd, hl => by
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hL, hS⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeUn, boxFin, box2, Src.code, hL],
        smallP_append.mpr ⟨hS, sp_boxSC (by omega)⟩⟩
  | _, _, .len a, ha, offs, dst, o, ho, hd, hl => by
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hL, hS⟩ := sp_compileExpr_cr h15 hwN a ha offs dst o ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, lenTail, hL],
        smallP_append.mpr ⟨hS, sp_lenTail (by omega)⟩⟩
  | _, _, .tconst a, ha, offs, dst, o, ho, hd, hl => by
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hL, hS⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeUn, tconstTail_length, hL],
        smallP_append.mpr ⟨hS, sp_tconstTail (by omega) (by omega)⟩⟩
  | _, _, .add a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb offs (dst + 2)
        (o + exprLen (loopBase (emptyOps S)) a) ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeBin, binFin, addOp, hLa, hLb]; omega,
        smallP_append.mpr ⟨smallP_append.mpr ⟨hSa, hSb⟩, sp_binAdd (by omega)⟩⟩
  | _, _, .sub a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb offs (dst + 2)
        (o + exprLen (loopBase (emptyOps S)) a) ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeBin, binFin, subOp, hLa, hLb]; omega,
        smallP_append.mpr ⟨smallP_append.mpr ⟨hSa, hSb⟩, sp_binSub (by omega)⟩⟩
  | _, _, .pair a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb offs (dst + 2)
        (o + exprLen (loopBase (emptyOps S)) a) ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeBin, boxFin, box2, Src.code, hLa, hLb]; omega,
        smallP_append.mpr ⟨smallP_append.mpr ⟨hSa, hSb⟩, sp_boxSS (by omega)⟩⟩
  | _, _, .take a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs dst o ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb offs (dst + 1)
        (o + exprLen (loopBase (emptyOps S)) a) ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, takeTail_length, hLa, hLb]; omega,
        smallP_append.mpr ⟨smallP_append.mpr ⟨hSa, hSb⟩, sp_takeTail (by omega) (by omega)⟩⟩
  | _, _, .letE a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 1) o ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb ((dst + 1) :: offs) (dst + 2)
        (o + exprLen (loopBase (emptyOps S)) a) (offs_cons (by omega) ho) (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeLet, copyFin_length, hLa, hLb]; omega,
        smallP_append.mpr ⟨smallP_append.mpr ⟨hSa, hSb⟩, sp_copyFin (by omega) (by omega)⟩⟩
  | _, _, .tset c a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨hc, ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLc, hSc⟩ := sp_compileExpr_cr h15 hwN c hc offs (dst + 1) o ho (by omega) (by omega)
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs (dst + 2)
        (o + exprLen (loopBase (emptyOps S)) c) ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb offs (dst + 3)
        (o + exprLen (loopBase (emptyOps S)) c + exprLen (loopBase (emptyOps S)) a)
        ho (by omega) (by omega)
      exact ⟨by simp [compileExpr, exprLen, codeTern, tsetTail_length, hLc, hLa, hLb]; omega,
        smallP_append.mpr ⟨smallP_append.mpr ⟨smallP_append.mpr ⟨hSc, hSa⟩, hSb⟩,
          sp_tsetTail (by omega) hwN h15 (by omega)⟩⟩
  | _, _, .caseOpt c a b, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨hc, ha, hb⟩ := h
      simp only [exprReq, exprLen] at hd hl
      obtain ⟨hLc, hSc⟩ := sp_compileExpr_cr h15 hwN c hc offs (dst + 1) o ho (by omega) (by omega)
      obtain ⟨hLa, hSa⟩ := sp_compileExpr_cr h15 hwN a ha offs dst
        (o + (exprLen (loopBase (emptyOps S)) c + 4) + 1) ho (by omega) (by omega)
      obtain ⟨hLb, hSb⟩ := sp_compileExpr_cr h15 hwN b hb ((dst + 2) :: offs) (dst + 3)
        (o + (exprLen (loopBase (emptyOps S)) c + 4) + exprLen (loopBase (emptyOps S)) a + 2 + 9)
        (offs_cons (by omega) ho) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · simp only [compileExpr, exprLen, codeCaseOpt, List.length_append, List.length_cons,
          List.length_nil, iteHead_length, payloadCopy_length, copyFin_length, hLc, hLa, hLb]
        omega
      · simp only [compileExpr, codeCaseOpt, smallP_append]
        exact ⟨⟨⟨⟨⟨⟨⟨hSc, sp_iteHead (by omega)⟩, sp_branch _ (by omega)⟩, hSa⟩,
          sp_jump (by omega)⟩, sp_payloadCopy (by omega) (by omega) (by omega)⟩, hSb⟩,
          sp_copyFin (by omega) (by omega)⟩
  | _, _, .foldrB K l z f, h, offs, dst, o, ho, hd, hl => by
      obtain ⟨hK, hlE, hzE, hfE⟩ := h
      have hReq : exprReq (loopBase (emptyOps S)) (.foldrB K l z f) =
          max 5 (max (exprReq (loopBase (emptyOps S)) z)
            (max (exprReq (loopBase (emptyOps S)) l + 1)
              (exprReq (loopBase (emptyOps S)) f + 4))) := rfl
      have hLen : exprLen (loopBase (emptyOps S)) (.foldrB K l z f) =
          exprLen (loopBase (emptyOps S)) l + exprLen (loopBase (emptyOps S)) z +
            exprLen (loopBase (emptyOps S)) f + 38 := rfl
      have hCode : compileExpr w (loopBase (emptyOps S)) (.foldrB K l z f) offs dst o =
          codeFoldrB K (compileExpr w (loopBase (emptyOps S)) l)
            (exprLen (loopBase (emptyOps S)) l)
            (compileExpr w (loopBase (emptyOps S)) z)
            (exprLen (loopBase (emptyOps S)) z)
            (compileExpr w (loopBase (emptyOps S)) f)
            (exprLen (loopBase (emptyOps S)) f) offs dst o := rfl
      rw [hReq] at hd
      rw [hLen] at hl ⊢
      rw [hCode]
      obtain ⟨hLz, hSz⟩ := sp_compileExpr_cr h15 hwN z hzE offs dst o ho (by omega) (by omega)
      obtain ⟨hLl, hSl⟩ := sp_compileExpr_cr h15 hwN l hlE offs (dst + 1)
        (o + exprLen (loopBase (emptyOps S)) z) ho (by omega) (by omega)
      obtain ⟨hLf, hSf⟩ := sp_compileExpr_cr h15 hwN f hfE ((dst + 3) :: dst :: offs) (dst + 4)
        (o + exprLen (loopBase (emptyOps S)) z + exprLen (loopBase (emptyOps S)) l + 22)
        (offs_cons (by omega) (offs_cons (by omega) ho)) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · simp only [codeFoldrB, List.length_append, List.length_cons, List.length_nil,
          foldrEntry_length, foldrFillPre_length, fillBody_length, initDW_length,
          foldrPost_length, hLz, hLl, hLf]
        omega
      · simp only [codeFoldrB, smallP_append]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSz, hSl⟩, sp_foldrEntry (by omega) (by omega) hK⟩,
          sp_branch _ (by omega)⟩, by simp [foldrFillPre, SmallP, SmallF]⟩,
          by simp [fillBody, SmallP, SmallF]⟩, sp_branch _ (by omega)⟩,
          by simp [initDW, SmallP, SmallF]⟩, hSf⟩, sp_foldrPost (by omega) (by omega)⟩,
          sp_branch _ (by omega)⟩
  | _, _, .unit, h, _, _, _, _, _, _
  | _, _, .bool _, h, _, _, _, _, _, _
  | _, _, .mulK _ _, h, _, _, _, _, _, _
  | _, _, .divK _ _, h, _, _, _, _, _, _
  | _, _, .modK _ _, h, _, _, _, _, _, _
  | _, _, .lt _ _, h, _, _, _, _, _, _
  | _, _, .eqN _ _, h, _, _, _, _, _, _
  | _, _, .not _, h, _, _, _, _, _, _
  | _, _, .and _ _, h, _, _, _, _, _, _
  | _, _, .ite _ _ _, h, _, _, _, _, _, _
  | _, _, .inl _, h, _, _, _, _, _, _
  | _, _, .inr _, h, _, _, _, _, _, _
  | _, _, .caseSum _ _ _, h, _, _, _, _, _, _
  | _, _, .op _ _, h, _, _, _, _, _, _
  | _, _, .nil, h, _, _, _, _, _, _
  | _, _, .cons _ _, h, _, _, _, _, _, _
  | _, _, .appendL _ _ _, h, _, _, _, _, _, _
  | _, _, .findB _ _ _, h, _, _, _, _, _, _
  | _, _, .anyB _ _ _, h, _, _, _, _, _, _
  | _, _, .mapB _ _ _, h, _, _, _, _, _, _
  | _, _, .tget _ _, h, _, _, _, _, _, _ => h.elim

private theorem crPostExpr_smallN {ℓ cap N : ℕ} {Pt : Type} (h1 : 1 ≤ N) (hcap : cap ≤ N) :
    CrExprSmallN N (crPostExpr (ℓ := ℓ) (Pt := Pt) cap) := by
  simp [crPostExpr, CrExprSmallN, h1, hcap]

private theorem sp_qSeg3N {N : Nat} : SmallP N qSeg3N := by
  simp [qSeg3N, SmallP, SmallF]

/-- `PrimW N` for `QueryGN.codeQueryN`. -/
theorem primW_codeQueryN {N lS lG lD : Nat} {serC guardC desC : Nat → List (RAMInstr numRegs)}
    (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o)) :
    PrimW N (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 4) (by omega)
  obtain ⟨hlG, hsG⟩ := hG (o + 4 + lS + 1) (by omega)
  obtain ⟨hlD, hsD⟩ := hD (o + 4 + lS + 1 + lG + 4) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [codeQueryN, qSeg1, qSeg3N, loadSlot, storeSlot, List.length_append,
      List.length_cons, List.length_nil, hlS, hlG, hlD]
    omega
  · simp only [codeQueryN, smallP_append]
    refine ⟨⟨⟨⟨⟨⟨sp_qSeg1 ho, hsS⟩, ?_⟩, hsG⟩, sp_qSeg3N⟩, hsD⟩,
      sp_storeSlot_regX (by omega)⟩
    simp [SmallP, SmallF]

/-- `PrimW N` for `Fig8ChallCodecs.codeQueryNPost`. -/
theorem primW_codeQueryNPost {N lS lG lD lPost rPost : Nat}
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {postGen : Gen}
    (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o))
    (hPost : ∀ (offs : Slots) (dst o : Nat), (∀ k ∈ offs, k ≤ N) →
      dst + rPost ≤ N → o + lPost ≤ N →
      (postGen offs dst o).length = lPost ∧ SmallP N (postGen offs dst o)) :
    PrimW N (codeQueryNPost serC guardC desC postGen lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6) (max 3 (rPost + 2)) := by
  intro offs dst o ho hd hl
  obtain ⟨hLq, hSq⟩ := primW_codeQueryN hS hG hD offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨hLp, hSp⟩ := hPost [dst + 1] (dst + 2) (o + (lS + lG + lD + 12))
    (by intro k hk; simp at hk; omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [codeQueryNPost, List.length_append, copyFin_length, hLq, hLp]
  · simp only [codeQueryNPost, smallP_append]
    exact ⟨⟨hSq, hSp⟩, sp_copyFin (by omega) (by omega)⟩

private theorem primW_mkSessPrimTagCode {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : cap ≤ N)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hS0 : ∀ o, o + S0.len ≤ N → SmallP N (S0.code o))
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    let e := mkSessPrimTagCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod
    PrimW N e.1 e.2.1 e.2.2.1 :=
  primW_codeQueryN
    (fun o ho => ⟨nwSerCode_length _ regX o,
      sp_nwSerCode _ regX o (by omega) hwN ho (hS0 (o + 5) (by omega))⟩)
    (fun _ ho => sp_pqLenGuardBlk hcap ho)
    (fun o ho => ⟨sLayPtDesCode_length w hw0 _ hcod o,
      sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hcod o ho⟩)

/-- **Shared primitive-tag `QueryW N` reduction** for `mkSessQueryCodeOfChal`: discharges all 32
primitive `SessOp` / `sample .pt` tags once and for all, leaving only `chalQC`'s challenger tags. -/
theorem mkSessQueryCodeOfChal_queryW {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : cap ≤ N)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I)
    (hChal : ∀ g₀ : I.Tag, PrimW N (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)) :
    QueryW N
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (mkSessQueryCodeOfChal hI w hw0 cap chalQC)) where
  primW g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · dsimp only [reSampQC, mkSessQueryCodeOfChal]
      exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
        (fun o' ho' => by
          dsimp only [ptEncDomSer, sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
    · cases o <;>
        (dsimp only [reSampQC, mkSessQueryCodeOfChal]
         exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
           (fun o' ho' => by
             dsimp only [symOpDomSer, sessDomSer] at ho' ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _)
    · cases o <;>
        (dsimp only [reSampQC, mkSessQueryCodeOfChal]
         exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
           (fun o' ho' => by
             dsimp only [grpOpDomSer, sessDomSer] at ho' ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _)
    · dsimp only [reSampQC, mkSessQueryCodeOfChal]
      exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
        (fun o' ho' => by
          dsimp only [ptDecDomSer, sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
    · cases o <;>
        (dsimp only [reSampQC, mkSessQueryCodeOfChal]
         exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
           (fun o' ho' => by
             dsimp only [curveOpDomSer, sessDomSer] at ho' ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _)
    · dsimp only [reSampQC, mkSessQueryCodeOfChal]
      split_ifs with ho
      · cases o <;> first
          | exact Bool.noConfusion ho
          | exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
              (fun o' ho' => by
                dsimp only [spqrFlatOpDomSer, sessDomSer] at ho' ⊢
                exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · dsimp only [reSampQC, mkSessQueryCodeOfChal]
        exact primW_mkSessPrimTagCode hw0 hwN h512 hPtN hℓN hcap hI _
          (fun o' ho' => by
            dsimp only [samplePtDomSer, sessDomSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
    · exact hChal g₀

/-- `SessOp` predicate bounding parametric `.hmacSha256Op w` tags to `w.1 < 2 ^ 32` (every
`.hmacSha256Op` in `FsAtomicOps`, `Fig8Atomic`, `SimFig8Crypto`, and E2E has `w = 1` or is
absent). -/
@[expose] def sessSmallOp : SessOp → Bool
  | .sym (.hmacSha256Op w) => decide (w.1 < 2 ^ 32)
  | _ => true

/-- Tag predicate on `sessBaseIface` bounding parametric `.hmacSha256Op w` tags to `w.1 < 2 ^ 32`
(unrestricted on all other 31 `SessOp`s, `.samplePt`, and all target challenger tags). -/
@[expose] def sessSmallTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op w))))), _⟩ => decide (w.1 < 2 ^ 32)
  | _ => true

/-- `QueryCode` clamped to `([], 0)` outside a decidable active-tag predicate `U`, agreeing
identically with `qc` on all `U g = true` tags while satisfying unrelativized `QueryL` across
parametric `ℕ+` tag families (such as `.hmacSha256Op w` for `w.1 ≥ 2 ^ 32`). -/
@[expose] def clampQueryCode {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Bool) (qc : QueryCode I) : QueryCode I where
  gQ g := if U g then qc.gQ g else fun _ _ _ => []
  lQ g := if U g then qc.lQ g else 0
  rQ := qc.rQ
  XQ := qc.XQ

theorem clampQueryCode_queryW {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {N : ℕ} (U : I.Tag → Bool) {qc : QueryCode I} (f : SampFn I)
    (h : QueryW N (reSampQC f qc)) :
    QueryW N (reSampQC f (clampQueryCode U qc)) where
  primW g := by
    dsimp only [reSampQC, clampQueryCode]
    split_ifs with hU
    · exact h.primW g
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩


private theorem flatMap_two_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_length bs]
      omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) hdiv)

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length]
  have := natToBits_len_le k n h
  simp only [List.length_cons, List.length_nil]
  omega

private theorem findIdx_go_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | _ :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]
      split
      · omega
      · have := findIdx_go_le p l (acc + 1); omega

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  simpa [List.idxOf, List.findIdx] using findIdx_go_le (· == a) l 0

private theorem sessOpTagBits_len_le (o : SessOp) (hs : sessSmallOp o = true) :
    (sessOpTagBits o).length ≤ 76 := by
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · have h0 : (BitCodec.encode (0 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by
      have := idxOf_le_length o symOpList
      have hL : symOpList.length = 10 := rfl
      omega
    have hi : (BitCodec.encode (symOpList.idxOf o + 1)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    cases o with
    | hmacSha256Op w =>
        have hw : w.1 < 2 ^ 32 := of_decide_eq_true hs
        have hz : (BitCodec.encode (0 : Nat)).length ≤ 2 := encode_nat_len_le (k := 0) (by decide)
        have hwB : (BitCodec.encode (w : Nat)).length ≤ 66 := encode_nat_len_le (k := 32) hw
        change (BitCodec.encode (0 : Nat) ++
          (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat))).length ≤ 76
        rw [List.length_append, List.length_append]
        omega
    | _ =>
        change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (_ + 1)).length ≤ 76
        rw [List.length_append]
        omega
  · have h1 : (BitCodec.encode (1 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : grpOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o grpOpList
      have hL : grpOpList.length = 8 := rfl
      omega
    have hi : (BitCodec.encode (grpOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · have h2 : (BitCodec.encode (2 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : spqrOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o spqrOpList
      have hL : spqrOpList.length = 12 := rfl
      omega
    have hi : (BitCodec.encode (spqrOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)
  · exact (encode_nat_len_le (n := 4) (k := 3) (by decide)).trans (by omega)
  · have h5 : (BitCodec.encode (5 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : curveOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o curveOpList
      have hL : curveOpList.length = 2 := rfl
      omega
    have hi : (BitCodec.encode (curveOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · exact (encode_nat_len_le (n := 6) (k := 3) (by decide)).trans (by omega)

private theorem mkSessPrimTagCode_len_eq {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    (mkSessPrimTagCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod).2.1 =
      (5 + S0.len + 5) +
      5 + (8 + sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) +
        12 := by
  dsimp only [mkSessPrimTagCode]
  rw [sLayPtDesLen_eq]

private theorem sessDomSer_len_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : SessOp) (ho : sessOpFlat o = true) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).len =
      12 * ([false] ++ sessOpTagBits o).length +
        flatSerLen (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomTy ℓ Pt o) [] :=
  prefixedFlatSer_len_eq regQ_ge13 ([false] ++ sessOpTagBits o) _ _

private theorem sessPtCod_plainLen_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    ∀ (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag),
      (∀ g₀, g ≠ .inr (.inr g₀)) →
      sLayPtPlainLen ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) ≤ 1300 := by
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hne
  · exact nomatch h
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · rw [show ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl ⟨.inr o, h⟩)) =
        ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o by cases o <;> rfl]
    cases o <;>
      (dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
         ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
         ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64, BV256,
         sLayPtPlainLen, aSortDesLen]
       omega)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact Nat.le_of_ble_eq_true rfl
  · exact absurd rfl (hne g₀)

/-- **Tag-relativized `QueryL C_L` reduction** (`4225 ≤ C_L`) on `sessSmallTag` for
`mkSessQueryCodeOfChal`: proves `(reSampQC f (clampQueryCode sessSmallTag …))` satisfies
unconditional `QueryL C_L`. -/
theorem mkSessQueryCodeOfChal_queryL {ℓ w cap C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I)
    (hChal : ∀ g₀ : I.Tag, chalQC.lQ g₀ + 6 ≤ C_L) :
    QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (clampQueryCode sessSmallTag (mkSessQueryCodeOfChal hI w hw0 cap chalQC))) where
  len_le g := by
    dsimp only [reSampQC, clampQueryCode]
    split_ifs with hs
    · rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
      · exact nomatch h
      · refine le_trans (b := 4225) ?_ hC
        have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I)
          (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) (fun _ hc => nomatch hc)
        have htag := sessOpTagBits_len_le .ptEnc rfl
        dsimp only [mkSessQueryCodeOfChal]
        erw [mkSessPrimTagCode_len_eq]
        dsimp only [ptEncDomSer]
        erw [sessDomSer_len_eq .ptEnc rfl]
        dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
          List.append, List.length]
        omega
      · refine le_trans (b := 4225) ?_ hC
        have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I)
          (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) (fun _ hc => nomatch hc)
        have htag := sessOpTagBits_len_le (.sym o) (by
          cases o <;> simp [sessSmallOp, sessSmallTag] at hs ⊢; exact hs)
        cases o <;>
          (dsimp only [mkSessQueryCodeOfChal]
           erw [mkSessPrimTagCode_len_eq]
           dsimp only [symOpDomSer]
           erw [sessDomSer_len_eq (.sym _) rfl]
           dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
             List.append, List.length] at htag ⊢
           omega)
      · refine le_trans (b := 4225) ?_ hC
        have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I)
          (.inl ⟨.inl (.inl (.inr o)), h⟩) (fun _ hc => nomatch hc)
        have htag := sessOpTagBits_len_le (.grp o) rfl
        cases o <;>
          (dsimp only [mkSessQueryCodeOfChal]
           erw [mkSessPrimTagCode_len_eq]
           dsimp only [grpOpDomSer]
           erw [sessDomSer_len_eq (.grp _) rfl]
           dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
             List.append, List.length] at htag ⊢
           omega)
      · refine le_trans (b := 4225) ?_ hC
        have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I)
          (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) (fun _ hc => nomatch hc)
        have htag := sessOpTagBits_len_le .ptDec rfl
        dsimp only [mkSessQueryCodeOfChal]
        erw [mkSessPrimTagCode_len_eq]
        dsimp only [ptDecDomSer]
        erw [sessDomSer_len_eq .ptDec rfl]
        dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
          List.append, List.length]
        omega
      · refine le_trans (b := 4225) ?_ hC
        have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I)
          (.inl ⟨.inl (.inr (.inr o)), h⟩) (fun _ hc => nomatch hc)
        have htag := sessOpTagBits_len_le (.curve o) rfl
        cases o <;>
          (dsimp only [mkSessQueryCodeOfChal]
           erw [mkSessPrimTagCode_len_eq]
           dsimp only [curveOpDomSer]
           erw [sessDomSer_len_eq (.curve _) rfl]
           dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
             List.append, List.length] at htag ⊢
           omega)
      · refine le_trans (b := 4225) ?_ hC
        have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I)
          (.inl ⟨.inr o, h⟩) (fun _ hc => nomatch hc)
        dsimp only [mkSessQueryCodeOfChal]
        split_ifs with ho
        · have htag := sessOpTagBits_len_le (.spqr o) rfl
          cases o <;> first
            | exact Bool.noConfusion ho
            | (erw [mkSessPrimTagCode_len_eq]
               dsimp only [spqrFlatOpDomSer]
               erw [sessDomSer_len_eq (.spqr _) rfl]
               dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
                 List.append, List.length] at htag ⊢
               omega)
        · show 0 + 6 ≤ 4225; omega
      · rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · refine le_trans (b := 4225) ?_ hC
          have hcod := sessPtCod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := I)
            (.inr (.inl ⟨.base .pt, h⟩)) (fun _ hc => nomatch hc)
          have htag := sessOpTagBits_len_le .samplePt rfl
          dsimp only [mkSessQueryCodeOfChal]
          erw [mkSessPrimTagCode_len_eq]
          dsimp only [samplePtDomSer]
          erw [sessDomSer_len_eq .samplePt rfl]
          dsimp only [flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
            List.append, List.length]
          omega
      · exact hChal g₀
    · omega

/-- **Shared primitive-tag `QueryR C_R` reduction** (`3 ≤ C_R`) for `mkSessQueryCodeOfChal`. -/
theorem mkSessQueryCodeOfChal_queryR' {ℓ w cap C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (mkSessQueryCodeOfChal hI w hw0 cap chalQC)) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · cases o <;> (show 1 + 2 ≤ C_R; omega)
    · dsimp only [reSampQC, mkSessQueryCodeOfChal]
      split_ifs <;> (show 1 + 2 ≤ C_R; omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · show 1 + 2 ≤ C_R; omega
    · exact hChal g₀

/-! ### 4.5 Closed `QueryW` / `QueryL` / `QueryR` for `cka`, `prng`, `fs`, `f8`, and `df` -/


/-- Closed `QueryW N` for `ckaSessQueryCode`. -/
theorem ckaSessQueryCode_queryW {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : cap ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (ckaSessQueryCode w hw0 cap)) :=
  mkSessQueryCodeOfChal_queryW hw0 hwN h512 hPtN hℓN hcap (ckaWireBij ℓ Pt) _ fun g₀ => by
    cases g₀ <;>
      (dsimp only [reSampQC, ckaSessQueryCode, mkSessQueryCodeOfChal, mkNativeChalQueryCode]
       exact primW_codeQueryN
         (fun o ho => ⟨nwSerCode_length _ regX o,
           sp_nwSerCode _ regX o (by omega) hwN ho (by
             dsimp only [ckaChalSer] at ho ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
         (fun _ ho => sp_pqLenGuardBlk hcap ho)
         (fun o ho => ⟨sLayPtDesCode_length w hw0 _ _ o,
           sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o ho⟩))

/-- Closed `QueryL C_L` (`4225 ≤ C_L`) for `clampQueryCode sessSmallTag (ckaSessQueryCode …)`. -/
theorem ckaSessQueryCode_queryL {ℓ w cap C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (ckaSessQueryCode w hw0 cap))) :=
  mkSessQueryCodeOfChal_queryL hw0 hC (ckaWireBij ℓ Pt) _ fun g₀ => by
    refine le_trans (b := 4225) ?_ hC
    cases g₀ <;>
      (dsimp only [mkNativeChalQueryCode, ckaChalSer, ckaChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

/-- Closed `QueryR C_R` (`3 ≤ C_R`) for `ckaSessQueryCode`. -/
theorem ckaSessQueryCode_queryR {ℓ w cap C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (ckaSessQueryCode w hw0 cap)) :=
  mkSessQueryCodeOfChal_queryR' hw0 hC (ckaWireBij ℓ Pt) _ fun _ => by change 1 + 2 ≤ C_R; omega

/-- Closed `QueryW N` for `prngSessQueryCode`. -/
theorem prngSessQueryCode_queryW {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : cap ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (prngSessQueryCode w hw0 cap)) :=
  mkSessQueryCodeOfChal_queryW hw0 hwN h512 hPtN hℓN hcap (prngWireBij ℓ Pt) _ fun g₀ => by
    cases g₀ <;>
      (dsimp only [reSampQC, prngSessQueryCode, mkSessQueryCodeOfChal, mkNativeChalQueryCode]
       exact primW_codeQueryN
         (fun o ho => ⟨nwSerCode_length _ regX o,
           sp_nwSerCode _ regX o (by omega) hwN ho (by
             dsimp only [prngChalSer] at ho ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
         (fun _ ho => sp_pqLenGuardBlk hcap ho)
         (fun o ho => ⟨sLayPtDesCode_length w hw0 _ _ o,
           sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o ho⟩))

/-- Closed `QueryL C_L` (`4225 ≤ C_L`) for `clampQueryCode sessSmallTag (prngSessQueryCode …)`. -/
theorem prngSessQueryCode_queryL {ℓ w cap C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (prngSessQueryCode w hw0 cap))) :=
  mkSessQueryCodeOfChal_queryL hw0 hC (prngWireBij ℓ Pt) _ fun g₀ => by
    refine le_trans (b := 4225) ?_ hC
    cases g₀ <;>
      (dsimp only [mkNativeChalQueryCode, prngChalSer, prngChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

/-- Closed `QueryR C_R` (`3 ≤ C_R`) for `prngSessQueryCode`. -/
theorem prngSessQueryCode_queryR {ℓ w cap C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (prngSessQueryCode w hw0 cap)) :=
  mkSessQueryCodeOfChal_queryR' hw0 hC (prngWireBij ℓ Pt) _ fun _ => by change 1 + 2 ≤ C_R; omega


/-- Closed `QueryW N` for `dfSessQueryCode`. -/
theorem dfSessQueryCode_queryW {ℓ w cap capNat N : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcap : cap ≤ N) (hcapNat : capNat ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (dfSessQueryCode w hw0 cap capNat)) :=
  mkSessQueryCodeOfChal_queryW hw0 hwN h512 hPtN hℓN hcap (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    cases g₀ with
    | cr =>
        dsimp only [reSampQC, dfSessQueryCode, mkSessQueryCodeOfChal, dfChalQC]
        exact primW_codeQueryNPost
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmDFChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk hcap ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
          (sp_compileExpr_cr (by omega) hwN (crPostExpr cap)
            (crPostExpr_smallN (by omega) hcap))
    | tr =>
        dsimp only [reSampQC, dfSessQueryCode, mkSessQueryCodeOfChal, dfChalQC]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmDFChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk hcap ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | ch =>
        dsimp only [reSampQC, dfSessQueryCode, mkSessQueryCodeOfChal, dfChalQC]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmDFChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk hcap ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | dl =>
        dsimp only [reSampQC, dfSessQueryCode, mkSessQueryCodeOfChal, dfChalQC]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmDFChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk hcap ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | ij =>
        dsimp only [reSampQC, dfSessQueryCode, mkSessQueryCodeOfChal, dfChalQC]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmDFChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk hcap ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | df =>
        dsimp only [reSampQC, dfSessQueryCode, mkSessQueryCodeOfChal, dfChalQC]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmDFChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk hcap ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)

/-- Closed `QueryL C_L` (`4225 ≤ C_L`) for `clampQueryCode sessSmallTag (dfSessQueryCode …)`. -/
theorem dfSessQueryCode_queryL {ℓ w cap capNat C_L : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (dfSessQueryCode w hw0 cap capNat))) :=
  mkSessQueryCodeOfChal_queryL hw0 hC (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    refine le_trans (b := 4225) ?_ hC
    cases g₀ with
    | tr | ch | dl | ij | df =>
        dsimp only [dfChalQC, fig8SmDFChalSer, fig8SmDFChalPrefix]
        rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
        dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega
    | cr =>
        dsimp only [dfChalQC, fig8SmDFChalSer, fig8SmDFChalPrefix]
        rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
        dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length, crPostExpr, exprLen,
          loopBase, foldrBLen]
        omega


/-! ### 4.6 Congruence onto `clampQueryCode` and direct `descBits < 2 ^ 48` closure -/

private theorem compReq_ec_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC₁ EC₂ : ExtCodeC O I)
    (hite : EC₁.iteReq = EC₂.iteReq) (hopt : EC₁.caseOptReq = EC₂.caseOptReq)
    (hsum : EC₁.caseSumReq = EC₂.caseSumReq) (hsmp : EC₁.sampleReq = EC₂.sampleReq)
    (hqry : EC₁.queryReq = EC₂.queryReq) (hitr : EC₁.iterReq = EC₂.iterReq)
    (hfnd : EC₁.findMReq = EC₂.findMReq) (hany : EC₁.anyMReq = EC₂.anyMReq)
    (hmap : EC₁.mapMReq = EC₂.mapMReq) (hcfm : EC₁.consumeFirstMReq = EC₂.consumeFirstMReq)
    (hfld : EC₁.foldMReq = EC₂.foldMReq) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E EC₁ cm = compReq E EC₂ cm
  | _, _, .ret _ => rfl
  | _, _, .sample _ _ => by dsimp only [compReq]; rw [hsmp]
  | _, _, .query _ _ => by dsimp only [compReq]; rw [hqry]
  | _, _, .bind c k => by
      dsimp only [compReq]
      rw [compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld c,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld k]
  | _, _, .ite _ c d => by
      dsimp only [compReq]
      rw [hite, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld c,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld d]
  | _, _, .caseOpt _ n s => by
      dsimp only [compReq]
      rw [hopt, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld n,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld s]
  | _, _, .caseSum _ l r => by
      dsimp only [compReq]
      rw [hsum, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld l,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld r]
  | _, _, .iter _ _ b => by
      dsimp only [compReq]
      rw [hitr, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld b]
  | _, _, .findM _ _ p => by
      dsimp only [compReq]
      rw [hfnd, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld p]
  | _, _, .anyM _ _ p => by
      dsimp only [compReq]
      rw [hany, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld p]
  | _, _, .mapM _ _ f => by
      dsimp only [compReq]
      rw [hmap, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld f]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [compReq]
      rw [hcfm, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld p]
  | _, _, .foldM _ _ _ f => by
      dsimp only [compReq]
      rw [hfld, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld f]

private theorem compileComp_ec_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (E : ExtCode O) (EC₁ EC₂ : ExtCodeC O I) (U : I.Tag → Prop)
    (hite : EC₁.ite = EC₂.ite ∧ EC₁.iteLen = EC₂.iteLen)
    (hopt : EC₁.caseOpt = EC₂.caseOpt ∧ EC₁.caseOptLen = EC₂.caseOptLen)
    (hsum : EC₁.caseSum = EC₂.caseSum ∧ EC₁.caseSumLen = EC₂.caseSumLen)
    (hsmp : EC₁.sample = EC₂.sample ∧ EC₁.sampleLen = EC₂.sampleLen)
    (hqry : ∀ g, U g → EC₁.query g = EC₂.query g ∧ EC₁.queryLen g = EC₂.queryLen g)
    (hitr : EC₁.iter = EC₂.iter ∧ EC₁.iterLen = EC₂.iterLen)
    (hfnd : EC₁.findM = EC₂.findM ∧ EC₁.findMLen = EC₂.findMLen)
    (hany : EC₁.anyM = EC₂.anyM ∧ EC₁.anyMLen = EC₂.anyMLen)
    (hmap : EC₁.mapM = EC₂.mapM ∧ EC₁.mapMLen = EC₂.mapMLen)
    (hcfm : EC₁.consumeFirstM = EC₂.consumeFirstM ∧ EC₁.consumeFirstMLen = EC₂.consumeFirstMLen)
    (hfld : EC₁.foldM = EC₂.foldM ∧ EC₁.foldMLen = EC₂.foldMLen) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn U cm →
      compLen E EC₁ cm = compLen E EC₂ cm ∧ compileComp w E EC₁ cm = compileComp w E EC₂ cm
  | _, _, .ret _, _ => ⟨rfl, rfl⟩
  | _, _, .sample _ _, _ =>
      ⟨by dsimp only [compLen, compileComp.compLen]; rw [hsmp.2],
       by dsimp only [compileComp]; rw [hsmp.1]⟩
  | _, _, .query g _, hU => by
      obtain ⟨hq, hql⟩ := hqry g hU
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hql],
        by dsimp only [compileComp]; rw [hq]⟩
  | _, _, .bind c k, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld k h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2],
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]⟩
  | _, _, .ite _ c d, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld d h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hite.2, hl1, hl2],
        by dsimp only [compileComp]; rw [hite.1, hl1, hl2, hc1, hc2]⟩
  | _, _, .caseOpt _ n s, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld n h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld s h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hopt.2, hl1, hl2],
        by dsimp only [compileComp]; rw [hopt.1, hl1, hl2, hc1, hc2]⟩
  | _, _, .caseSum _ l r, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld l h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld r h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hsum.2, hl1, hl2],
        by dsimp only [compileComp]; rw [hsum.1, hl1, hl2, hc1, hc2]⟩
  | _, _, .iter _ _ b, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld b h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hitr.2, hl1],
        by dsimp only [compileComp]; rw [hitr.1, hl1, hc1]⟩
  | _, _, .findM _ _ p, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld p h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hfnd.2, hl1],
        by dsimp only [compileComp]; rw [hfnd.1, hl1, hc1]⟩
  | _, _, .anyM _ _ p, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld p h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hany.2, hl1],
        by dsimp only [compileComp]; rw [hany.1, hl1, hc1]⟩
  | _, _, .mapM _ _ f, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld f h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hmap.2, hl1],
        by dsimp only [compileComp]; rw [hmap.1, hl1, hc1]⟩
  | _, _, .consumeFirstM _ _ p _, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld p h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hcfm.2, hl1],
        by dsimp only [compileComp]; rw [hcfm.1, hl1, hc1]⟩
  | _, _, .foldM _ _ _ f, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld f h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hfld.2, hl1],
        by dsimp only [compileComp]; rw [hfld.1, hl1, hc1]⟩

/-- `compReq` agrees identically under `clampQueryCode U qc`. -/
theorem compReq_clampQueryCode_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t) :
    compReq E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc)) cm =
    compReq E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 (clampQueryCode U qc))) cm :=
  compReq_ec_eq
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    E
    (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (sessBaseExtCodeC w hw0 qc))
    (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (sessBaseExtCodeC w hw0 (clampQueryCode U qc)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl cm

/-- Under `QueriesIn (fun g => U g = true) cm`, both `compLen` and `compileComp` agree identically
between `qc` and `clampQueryCode U qc`. -/
theorem compileComp_clampQueryCode_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t)
    (h : QueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (fun g => U g = true) cm) :
    compLen E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc)) cm =
    compLen E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 (clampQueryCode U qc))) cm ∧
    compileComp w E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc)) cm =
    compileComp w E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 (clampQueryCode U qc))) cm :=
  compileComp_ec_eq
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    w E
    (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (sessBaseExtCodeC w hw0 qc))
    (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (sessBaseExtCodeC w hw0 (clampQueryCode U qc)))
    (fun g => U g = true)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun g hU => by
      dsimp only [reSampEC, sessBaseExtCodeC,
        Computational.Proofs.WordRAM.Compile.ExtAssembleC.asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC, clampQueryCode]
      simp only [hU, ↓reduceIte]
      exact ⟨trivial, trivial⟩)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ cm h

/-- Under `RedQueriesIn (fun g => U g = true) R_re`, `compileRedB` agrees identically between `qc`
and `clampQueryCode U qc`. -/
theorem compileRedB_clampQueryCode_eq {ℓ B w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Bool)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) G Cd rIn aIn aOut out)
    (rc : RedCode)
    (hU : RedQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (fun g => U g = true) R_re) :
    compileRedB B w E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc)) R_re rc =
    compileRedB B w E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 (clampQueryCode U qc))) R_re rc := by
  have hi := (compileComp_clampQueryCode_eq hw0 U qc E R_re.init hU.init).2
  have hh := (compileComp_clampQueryCode_eq hw0 U qc E R_re.handle hU.handle).2
  have hf := (compileComp_clampQueryCode_eq hw0 U qc E R_re.finish hU.finish).2
  dsimp only [compileRedB, compilePhase]
  rw [hi, hh, hf]


/-- Operator predicate on `atomicFig8Ops` bounding `.hmacSha256Op w` to `w.1 < 2 ^ 32` (`true` on
every `.hmacSha256Op 1` in `FsAtomicOps` and `Fig8Atomic`, and `true` on every other operator). -/
@[expose] def fig8SmallHmacOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Bool
  | .inl (.inr (.inr (.hmacSha256Op w))) => decide (w.1 < 2 ^ 32)
  | _ => true

/-- Operator predicate on `atomicSessionOps` bounding `.hmacSha256Op w` to `w.1 < 2 ^ 32`. -/
@[expose] def sessSmallHmacOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inr (.inr (.hmacSha256Op w))))) => decide (w.1 < 2 ^ 32)
  | _ => true

private theorem exprOps_inlOpsE_local {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      ExprOps P e → ExprOps Q (inlOpsE (O₂ := O₂) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inlOpsE_local hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOps_inlOpsE_local hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_inlOpsE_local hPQ a h.1, exprOps_inlOpsE_local hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_inlOpsE_local hPQ a h.1, exprOps_inlOpsE_local hPQ b h.2.1,
        exprOps_inlOpsE_local hPQ c h.2.2⟩

private theorem compOps_inlOpsC_local {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      CompOps P c → CompOps Q (inlOpsC (O₂ := O₂) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_inlOpsE_local hPQ e h
  | _, _, .bind c k, h => ⟨compOps_inlOpsC_local hPQ c h.1, compOps_inlOpsC_local hPQ k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_inlOpsE_local hPQ b h.1, compOps_inlOpsC_local hPQ c h.2.1,
        compOps_inlOpsC_local hPQ d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => ⟨exprOps_inlOpsE_local hPQ e h.1, compOps_inlOpsC_local hPQ body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_inlOpsE_local hPQ l h.1, compOps_inlOpsC_local hPQ p h.2.1,
        exprOps_inlOpsE_local hPQ mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_inlOpsE_local hPQ l h.1, exprOps_inlOpsE_local hPQ z h.2.1,
        compOps_inlOpsC_local hPQ f h.2.2⟩

private theorem queriesIn_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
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
      exact ⟨queriesIn_dropSamplePtC_local U c h.1 hc.1,
        queriesIn_dropSamplePtC_local U k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC_local U c h.1 hc.1,
        queriesIn_dropSamplePtC_local U d h.2 hc.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc | _, _, .consumeFirstM _ _ body _, h, hc
  | _, _, .foldM _ _ _ body, h, hc => queriesIn_dropSamplePtC_local U body h hc

private theorem queriesIn_all_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_all_local hU c, queriesIn_all_local hU k⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      queriesIn_all_local hU body

/-- Transfer `RedOps (fun o => sessSmallHmacOpB o = true) R` to `RedQueriesIn sessSmallTag` on
`liftSessBaseRed`. -/
theorem liftSessBaseRed_queriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessSmallHmacOpB o = true) R) :
    RedQueriesIn (fun g => sessSmallTag g = true)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) := by
  have hQU : ∀ o, sessSmallHmacOpB (K := K) (decT := decT) o = true →
      ∀ (ho : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true),
      sessSmallTag (I := I) (Sum.inl ⟨o, ho⟩) = true := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) hQ _
    · rfl
    · rfl
    · cases o <;> exact hQ
    · rfl
    · rfl
    · rfl
    · rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_liftC
      (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (U := fun g => sessSmallTag (I := I) g = true)
      (fun _ _ => rfl) c
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hQU c hc)
      (queriesIn_all_local (fun _ => rfl) c)
  exact ⟨queriesIn_dropSamplePtC_local _ _ _ (hlift R.init h.1),
    queriesIn_dropSamplePtC_local _ _ _ (hlift R.handle h.2.1),
    queriesIn_dropSamplePtC_local _ _ _ (hlift R.finish h.2.2)⟩

/-- Transfer `RedOps (fun o => fig8SmallHmacOpB o = true) R₀` directly to
`RedQueriesIn sessSmallTag` on `reSampR f (liftSessBaseRed … (fig8ToSessOps K decT R₀))`. -/
theorem reSamp_liftFig8_queriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => fig8SmallHmacOpB o = true) R₀) :
    RedQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => sessSmallTag g = true)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) := by
  have hstep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t),
      CompOps (fun o => fig8SmallHmacOpB o = true) c →
      CompOps (fun o => sessSmallHmacOpB (K := K) (decT := decT) o = true)
        (inlOpsC (inlOpsC c)) := fun c hc =>
    compOps_inlOpsC_local
      (P := fun o => sessSmallHmacOpB (K := K) (decT := decT) (.inl o) = true)
      (fun _ ho => ho) (inlOpsC c)
      (compOps_inlOpsC_local
        (fun o ho => by
          rcases o with (p | (_ | o)) | _ <;> first | rfl | (cases o <;> exact ho)) c hc)
  have hb := liftSessBaseRed_queriesIn_small (I := I) (R := fig8ToSessOps K decT R₀)
    ⟨hstep R₀.init h.1, hstep R₀.handle h.2.1, hstep R₀.finish h.2.2⟩
  exact ⟨(queriesIn_reSampC f _ _).mpr hb.init,
    (queriesIn_reSampC f _ _).mpr hb.handle,
    (queriesIn_reSampC f _ _).mpr hb.finish⟩

/-- Closed `QueryW N` for per-tag `fsSessQueryCode_at`. -/
theorem fsSessQueryCode_at_queryW {ℓ w capPrim capNat N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapPrim : capPrim ≤ N) (hcapTag : ∀ g₀, capTag g₀ ≤ N) (hcapNat : capNat ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryW hw0 hwN h512 hPtN hℓN hcapPrim (fsaeadHeaderWireBij ℓ Pt) _
    fun g₀ => by
      cases g₀ <;>
        (dsimp only [reSampQC, fsSessQueryCode_at, mkSessQueryCodeOfChal, fsChalQC_at,
           mkNativeChalQueryCodeCap_at]
         exact primW_codeQueryN
           (fun o ho => ⟨nwSerCode_length _ regX o,
             sp_nwSerCode _ regX o (by omega) hwN ho (by
               dsimp only [fsaeadHeaderChalSer] at ho ⊢
               exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
           (fun _ ho => sp_pqLenGuardBlk (hcapTag _) ho)
           (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
             sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩))

/-- Closed `QueryL C_L` (`4225 ≤ C_L`) for per-tag `fsSessQueryCode_at`. -/
theorem fsSessQueryCode_at_queryL {ℓ w capPrim capNat C_L : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (fsSessQueryCode_at w hw0 capPrim capTag capNat))) :=
  mkSessQueryCodeOfChal_queryL hw0 hC (fsaeadHeaderWireBij ℓ Pt) _ fun g₀ => by
    refine le_trans (b := 4225) ?_ hC
    cases g₀ <;>
      (dsimp only [fsChalQC_at, mkNativeChalQueryCodeCap_at, fsaeadHeaderChalSer, fsaeadChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
       dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

/-- Closed `QueryR C_R` (`3 ≤ C_R`) for per-tag `fsSessQueryCode_at`. -/
theorem fsSessQueryCode_at_queryR {ℓ w capPrim capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryR' hw0 hC (fsaeadHeaderWireBij ℓ Pt) _ fun _ => by
    change 1 + 2 ≤ C_R; omega

/-- Closed `QueryW N` for per-tag `f8SessQueryCode_at`. -/
theorem f8SessQueryCode_at_queryW {ℓ w capPrim capNat N : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapPrim : capPrim ≤ N) (hcapTag : ∀ g₀, capTag g₀ ≤ N) (hcapNat : capNat ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryW hw0 hwN h512 hPtN hℓN hcapPrim (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    cases g₀ with
    | cr =>
        dsimp only [reSampQC, f8SessQueryCode_at, mkSessQueryCodeOfChal, f8ChalQC_at]
        exact primW_codeQueryNPost
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk (hcapTag .cr) ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
          (sp_compileExpr_cr (by omega) hwN (crPostExpr (capTag .cr))
            (crPostExpr_smallN (by omega) (hcapTag .cr)))
    | tr =>
        dsimp only [reSampQC, f8SessQueryCode_at, mkSessQueryCodeOfChal, f8ChalQC_at]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk (hcapTag .tr) ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | ch =>
        dsimp only [reSampQC, f8SessQueryCode_at, mkSessQueryCodeOfChal, f8ChalQC_at]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk (hcapTag .ch) ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | dl =>
        dsimp only [reSampQC, f8SessQueryCode_at, mkSessQueryCodeOfChal, f8ChalQC_at]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk (hcapTag .dl) ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)
    | ij =>
        dsimp only [reSampQC, f8SessQueryCode_at, mkSessQueryCodeOfChal, f8ChalQC_at]
        exact primW_codeQueryN
          (fun o ho => ⟨nwSerCode_length _ regX o,
            sp_nwSerCode _ regX o (by omega) hwN ho (by
              dsimp only [fig8SmChalSer] at ho ⊢
              exact sp_prefixedFlatSer regQ_ge13 _ _ _ _ (by omega))⟩)
          (fun _ ho => sp_pqLenGuardBlk (hcapTag .ij) ho)
          (fun o ho => ⟨sLayPtDesCodeCap_length w hw0 capNat _ _ o,
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcapNat _ _ o ho⟩)

/-- Closed `QueryL C_L` (`4225 ≤ C_L`) for per-tag `f8SessQueryCode_at`. -/
theorem f8SessQueryCode_at_queryL {ℓ w capPrim capNat C_L : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (f8SessQueryCode_at w hw0 capPrim capTag capNat))) :=
  mkSessQueryCodeOfChal_queryL hw0 hC (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    refine le_trans (b := 4225) ?_ hC
    cases g₀ with
    | tr | ch | dl | ij =>
        dsimp only [f8ChalQC_at, fig8SmChalSer, fig8SmChalPrefix]
        rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
        dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega
    | cr =>
        dsimp only [f8ChalQC_at, fig8SmChalSer, fig8SmChalPrefix]
        rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
        dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length, crPostExpr, exprLen,
          loopBase, foldrBLen]
        omega

/-- Closed `QueryR C_R` (`32 ≤ C_R`) for per-tag `f8SessQueryCode_at`. -/
theorem f8SessQueryCode_at_queryR {ℓ w capPrim capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hC : 32 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryR' hw0 (by omega) (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    refine le_trans (b := 32) ?_ hC
    cases g₀ with
    | tr | ch | dl | ij => simp only [f8ChalQC_at]; omega
    | cr => simp only [f8ChalQC_at, crPostExpr, exprReq, loopBase, foldrBReq]; omega

end CodeSizeAndQueryCaps

end Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
