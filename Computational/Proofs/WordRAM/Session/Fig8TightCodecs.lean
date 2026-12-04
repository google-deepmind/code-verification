/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import NoListLay appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import fig8SmCodecCode, fig8SmDFCodecCode, fig8SmRTSer, and f8SessQueryCode_at appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import mkSessQueryCodeAll and sessUnliftedOpB appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.NatFieldsFit

/-!
# Tight `n`-Slope Phase & Query Codecs for Regime B (`Session/Fig8TightCodecs`)

**Not trusted.**

At `RAMWidthOK` Regime B (`w = 192`, `n = 2 ^ 130`, `q = 2 ^ 30`, `qep = 1`),
`HeadlineAbstract.sessionStepTimeMax ℓ qep q n` allocates a per-step `n`-linear budget of
`1,024 * n`. Without modifying the instruction sequences of `Fig8PhaseCodecs` or `Fig8ChallCodecs`,
this module proves tight `n`-slope bounds on the existing phase and query codec blocks:

1. **Uniform `67`-slope native deserialization on list-free layouts (`ndesTD65`)**:
   * `ndes_cost_65` and `sLayPtCap_cost_65`: for every list-free layout (`NoListLay L = true` /
     `tyNoList t = true`), `alloc v + time v ≤ 65 * |layEnc v| + layConst65 L`, yielding
     `ndesTD65 L w m := 67 * m + layConst65 L + w + 16`.
   * `sLayPt_desFOKN_fpSt_tight`, `sLayPt_desFOKN_of_fits_tight`, and `sLayPt_desFOKN_clamp_tight`.
2. **Tight `Phase.DesOK` (`67 * |encode q|`) and arm-split `SerNatOKP` (`96 * |bits r|` on arms 0/1)**:
   * `fig8SmCodecCode_step_desOK_tight` (`67 * |encode t| + w + 2098 ≤ tD`) on `fig8SmCodecCode`.
   * `fig8SmDFCodecCode_step_desOK_tight` (`67 * |encode t| + w + 2124 ≤ tD`) on `fig8SmDFCodecCode`.
   * `fig8SmRTSerBound` and `fig8SmRSerCode_serNatOKP_split`: arms 0 and 1 (`Option fig8CtT` and
     `Option (smRrT …)`) run in `2 * (11 + (48 * |bits r| + 512))` steps (`96 * |bits r|`), while
     only arm 2 (`.cr`, whose bit length has `0 * n` slope) uses `9 * w + 160`.
3. **Answer-cap-evaluated `PrimOKC` (`queryPrimOKN_clamp_cap`) and tight `QueryCode`s**:
   * Evaluates `tD` at `capAns` (the answer suffix cap `capPrim` or `capTag g₀`) instead of
     `Lx = |query| + cap`, eliminating the query-length contribution from answer deserialization on
     all 32 primitive tags (`mkSessQueryCodeOfChal_cap`, `mkSessQueryCodeAll_cap`) and using
     `ndesTD65` (`67 * capTag g₀`) on all list-free challenger tags (`fsSessQueryCode_tight`,
     `f8SessQueryCode_tight`, `dfSessQueryCode_tight`, `ckaSessQueryCode_tight`,
     `prngSessQueryCode_tight`). All `gQ`, `lQ`, `rQ` fields remain definitionally equal to the
     underlying `QueryCode`s, so `compileRedB` programs and `QueryW` / `QueryL` / `QueryR` caps
     transfer directly.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMProgram packBits wordsFor writeWords)
open ReductionDsl (BV256 Comp CostedReduction Env FSAEADTag GameCodec Iface Ops PK PlainT PtT
  SMTag SMTagDF Sig Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface
  emptyOps fig8CtOfV fig8CtT fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fig8StT
  fsaeadHeaderIface lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK SerFOK SerFPost desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast compileExpr exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Slots ValFitsW
  guardRun numRegs regFp regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB DetB.queries QFree.append det_seq
  det_straight noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navStep navSteps rC rONE
  rR rWR rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK regC regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs loadSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time TailPost TailPre envHead
  envHead_cons framePre_head mem_gsupp_query qSeg1 qSeg1_exec qSeg1_length qSeg1_safe qSeg4_safe
  queryCfg_regs_ne queryCfg_regs_outLen regD regQ runIn_none_of_block unpackWords_writeWords_take
  wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptAlloc ndesOptTime ndesProd ndesSum
  ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs bitsAt_norm div_le_wordsFor div_split
  load_facts nwCode nwP nwP_facts nwP_length nwP_safe nw_desFOKN qfree_nwP)
open Computational.Proofs.WordRAM.Native.DesI (NScratch ndesBase ndesBool ndesFix ndesNat ndesUnit
  nscr_ne)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay NoListTag)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ntagCons ntagConsAlloc ntagConsTime
  ntagOne)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay LayOK TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size rdNatT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc
  sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc
  sLay_smRr_layEnc spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr curveOpDomSer
  curveOpDomSer_bits fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr flatSer flatSer_time_le flatTimeConst fsaeadHeaderChalSer
  fsaeadHeaderChalSer_bits_inr grpOpDomSer grpOpDomSer_bits layNoNatTag lawful_wireBij_domCodec
  prngChalSer prngChalSer_bits_inr ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits
  regQ_ge13 samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat
  symOpDomSer symOpDomSer_bits valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat clampNat_eq_self
  f8ChalQC_at f8SessQueryCode_at fig8CapNat fig8ChalAnsA_at fig8ChalAnsA_at_prim
  fig8Cod_adm_ne_cr fsCapNat fsChalAnsA_at fsChalAnsA_at_prim fsChalQC_at fsSessQueryCode_at
  layEnc_clampNat_length_le natLeavesLt_clampNat ndesNatCap ndesOptCap ndesProdCap ndesSumCap
  sLayPtCap sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_ndes_clamp_ok
  valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (cka_primAdd_domain fig8ToSessOps
  liftSessBaseRed prng_primAdd_domain reSampEC sessBaseIface sessBaseWireBij sessReSampFn
  sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK ckaG_sigma_split
  fig8DFG_sigma_split fig8G_sigma_split fig8ToSessOps_redOps fig8UnliftedOpB fsG_sigma_split
  mkSessQueryCodeOfChal pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits prngG_sigma_split reSampQC
  reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC sessFlatTag sessPureExtCode
  sessRedGenOK1_of_queryCodeOKOn sessUnliftedOpB sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (assoc5Code assoc5Code_length
  assoc5Val assoc5Val_fig8SmQLOfQ assoc6Code assoc6Code_length assoc6Val assoc6Val_fig8SmDFQLOfQ
  assocSumCode_length assocSumVal clampQueryCode desFOK_assocSum desFOK_of_desFOKN_zero
  f8SessQueryCode_at_queryL f8SessQueryCode_at_queryR f8SessQueryCode_at_queryW fig8SmCodecCode
  fig8SmDFCodecCode fig8SmDFQL fig8SmDFQLOfQ fig8SmDFQL_adm fig8SmDFQL_layEnc fig8SmQL fig8SmQLOfQ
  fig8SmQL_adm fig8SmQL_layEnc fig8SmRSerCode fig8SmRSerLen fig8SmRTSer fig8SmRTSer_time_le
  fsSessQueryCode_at_queryL fsSessQueryCode_at_queryR fsSessQueryCode_at_queryW
  natLeavesFit_fig8SmDFQLOfQ natLeavesFit_fig8SmQLOfQ ofNSerI ofTSerI phaseDesAssoc5Code
  phaseDesAssoc5Len phaseDesAssoc6Code phaseDesAssoc6Len serNatOKP_of_nwTSer4Code sessSmallTag
  sumL5 sumL6 sumR5 sumR6 tser4UntaggedSum valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8DFAnsFwd fig8DFToQ
  fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsBack fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij
  prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP)

namespace Computational.Proofs.WordRAM.Session.Fig8TightCodecs

/-! ## 1. Uniform `67`-Slope Native Deserialization on List-Free Layouts (`ndesTD65`) -/

section TightDes65

variable {S : Sig}

mutual

/-- Additive constant of a list-free layout under uniform `65`-per-bit slope (`36` on `.nat` so
both `ndesNat` and `ndesNatCap` are covered). -/
@[expose] def layConst65 : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool => 25
  | _, .nat => 36
  | _, .natFix k => 16 * k + 9
  | _, .base _ fr => 64 * Frame.size fr + 18
  | _, .opt L => layConst65 L + 35
  | _, .sum L M => max (layConst65 L) (layConst65 M) + 38
  | _, .prod L M => layConst65 L + layConst65 M + 12
  | _, .list L => layConst65 L + 47
  | _, .tag T => tagConst65 T + 46

/-- Additive constant of a tag chain under uniform `65`-per-bit slope. -/
@[expose] def tagConst65 : {t : Ty S} → TagLay t → Nat
  | _, .one L => layConst65 L
  | _, .cons L T => max (layConst65 L) (tagConst65 T) + 15

end

section Cost65

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

mutual

/-- **Uniform `65`-per-bit `alloc + time` bound for list-free `ndes`.** -/
theorem ndes_cost_65 (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
      NoListLay L = true → ∀ v : t.denote,
        (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
          65 * (layEnc enc L v).length + layConst65 L
  | _, .unit, _, _, _ => by simp [ndes, ndesUnit, layConst65]
  | _, .bool, _, _, _ => by simp [ndes, ndesBool, layConst65, layEnc]
  | _, .nat, _, _, v => by simp [ndes, ndesNat, layConst65, layEnc, rdNatT]; omega
  | _, .natFix k, _, _, _ => by simp [ndes, ndesFix, layConst65]
  | _, .base b fr, _, _, v => by
      have hw1 := wordsFor_le_self w (enc b v).length
      simp only [ndes, ndesBase, layConst65, layEnc]
      omega
  | _, .opt L, _, _, none => by
      simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst65, layEnc]; omega
  | _, .opt L, hL, hn, some a => by
      have ih := ndes_cost_65 hw L hL hn a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst65, layEnc,
        List.length_cons] at ih ⊢
      omega
  | _, .sum L M, hL, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_cost_65 hw L hL.1 hn1 a
      have hc : layConst65 L ≤ max (layConst65 L) (layConst65 M) := le_max_left _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst65, layEnc,
        List.length_cons] at ih ⊢
      omega
  | _, .sum L M, hL, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_cost_65 hw M hL.2 hn2 b
      have hc : layConst65 M ≤ max (layConst65 L) (layConst65 M) := le_max_right _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst65, layEnc,
        List.length_cons] at ih ⊢
      omega
  | _, .prod L M, hL, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := ndes_cost_65 hw L hL.1 hn1 v.1
      have ih2 := ndes_cost_65 hw M hL.2 hn2 v.2
      simp only [ndes, ndesProd, layConst65, layEnc, List.length_append] at ih1 ih2 ⊢
      omega
  | _, .list _, _, hn, _ => Bool.noConfusion hn
  | _, .tag T, hL, hn, v => by
      have ih := ntag_cost_65 hw T hL.2 hn v
      simp only [ndes, ndesTag, layConst65, layEnc, rdNatT, List.length_append] at ih ⊢
      omega

/-- **Uniform `65`-per-bit `alloc + time` bound for list-free `ntag`.** -/
theorem ntag_cost_65 (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
      NoListTag T = true → ∀ v : t.denote,
        (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
          65 * (tagPay enc T v).length + tagConst65 T
  | _, .one L, hT, hn, v => by
      have ih := ndes_cost_65 hw L hT hn v
      simpa only [ntag, ntagOne, tagConst65, tagPay] using ih
  | _, .cons L T, hT, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_cost_65 hw L hT.1 hn1 a
      have hc : layConst65 L ≤ max (layConst65 L) (tagConst65 T) := le_max_left _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst65, tagPay] at ih ⊢
      omega
  | _, .cons L T, hT, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ntag_cost_65 hw T hT.2 hn2 b
      have hc : tagConst65 T ≤ max (layConst65 L) (tagConst65 T) := le_max_right _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst65, tagPay] at ih ⊢
      omega

end

end Cost65

/-- Tight `DesFOKN` step/heap budget `67 * m + layConst65 L + w + 16` on list-free `L`. -/
@[expose] def ndesTD65 {t : Ty S} (L : Lay t) (w m : Nat) : Nat :=
  67 * m + layConst65 L + w + 16

theorem ndesTD65_mono {t : Ty S} (L : Lay t) (w : Nat) : Monotone (ndesTD65 L w) := by
  intro a b hab
  unfold ndesTD65
  omega

/-- **`ndes` meets `DesFOKN` with tight `67`-slope budget `ndesTD65 L w`.** -/
theorem ndes_desFOKN_65 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesTD65 L w) In := by
  refine nw_desFOKN (ndes w enc hw L hL) hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep
    (fun bs v hv => ?_) hc
  obtain ⟨rfl, hl, hvf⟩ := hIn bs v hv
  refine ⟨rfl, hl, hvf, ?_⟩
  have hcst := ndes_cost_65 (enc := enc) hw L hL hn v
  unfold ndesTD65
  omega

/-- Syntactic list-free check on `Ty S` (`false` on `.list` and `.tbl`). -/
@[expose] def tyNoList : Ty S → Bool
  | .unit => true
  | .bool => true
  | .nat => true
  | .base _ => true
  | .opt t => tyNoList t
  | .prod t u => tyNoList t && tyNoList u
  | .sum t u => tyNoList t && tyNoList u
  | .list _ => false
  | .tbl _ => false

theorem noListLay_sLayPt_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      NoListLay (sLayPt ℓ Pt t h) = tyNoList t
  | .unit, _ | .bool, _ | .nat, _ | .base _, _ | .list _, _ => rfl
  | .opt t, h => noListLay_sLayPt_eq t h
  | .prod t u, h | .sum t u, h => by
      simp only [sLayPt, NoListLay, tyNoList, noListLay_sLayPt_eq t h.1, noListLay_sLayPt_eq u h.2]
  | .tbl _, h => h.elim

/-- Closed `Nat` formula for `layConst65 (sLayPt ℓ Pt t h)` on `adm` types (independent of `ℓ`,
`Pt`, and `w`). -/
@[expose] def sLayPtC65 {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 25
  | .nat => 36
  | .base _ => 82
  | .opt t => sLayPtC65 t + 35
  | .prod t u => sLayPtC65 t + sLayPtC65 u + 12
  | .sum t u => max (sLayPtC65 t) (sLayPtC65 u) + 38
  | .list t => sLayPtC65 t + 47
  | .tbl _ => 0

theorem layConst65_sLayPt_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layConst65 (sLayPt ℓ Pt t h) = sLayPtC65 t
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .nat, _, _ => rfl
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, aFramePt, Option.getD, layConst65, Frame.size, sLayPtC65]
  | .opt t, h, ha => by
      simp only [sLayPt, layConst65, sLayPtC65, layConst65_sLayPt_eq t h ha]
  | .prod t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layConst65, sLayPtC65, layConst65_sLayPt_eq t h.1 h1,
        layConst65_sLayPt_eq u h.2 h2]
  | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layConst65, sLayPtC65, layConst65_sLayPt_eq t h.1 h1,
        layConst65_sLayPt_eq u h.2 h2]
  | .list t, h, ha => by
      simp only [sLayPt, layConst65, sLayPtC65, layConst65_sLayPt_eq t h ha]
  | .tbl _, h, _ => h.elim

/-- **Uniform `65`-per-bit `alloc + time` bound for `sLayPtCap` on list-free types.** -/
theorem sLayPtCap_cost_65 {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      tyNoList t = true → ∀ v : t.denote,
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v +
          (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).time v ≤
        65 * (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length +
          layConst65 (sLayPt ℓ Pt t h)
  | .unit, h, _, v => ndes_cost_65 hw (sLayPt ℓ Pt .unit h) (sLayPt_layW w .unit h) rfl v
  | .bool, h, _, v => ndes_cost_65 hw (sLayPt ℓ Pt .bool h) (sLayPt_layW w .bool h) rfl v
  | .base b, h, _, v =>
      ndes_cost_65 hw (sLayPt ℓ Pt (.base b) h) (sLayPt_layW w (.base b) h) rfl v
  | .nat, _, _, v => by
      simp only [sLayPtCap, ndesNatCap, sLayPt, layConst65, layEnc]
      dsimp only [rdNatT]
      omega
  | .prod t u, h, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := sLayPtCap_cost_65 (capNat := capNat) hw t h.1 hn1 v.1
      have ih2 := sLayPtCap_cost_65 (capNat := capNat) hw u h.2 hn2 v.2
      simp only [sLayPtCap, ndesProdCap, sLayPt, layConst65, layEnc,
        List.length_append] at ih1 ih2 ⊢
      omega
  | .opt _, _, _, none => by simp [sLayPtCap, ndesOptCap, sLayPt, layConst65, layEnc]; omega
  | .opt t, h, hn, some a => by
      have ih := sLayPtCap_cost_65 (capNat := capNat) hw t h hn a
      simp only [sLayPtCap, ndesOptCap, sLayPt, layConst65, layEnc, List.length_cons] at ih ⊢
      omega
  | .sum t u, h, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := sLayPtCap_cost_65 (capNat := capNat) hw t h.1 hn1 a
      have hc : layConst65 (sLayPt ℓ Pt t h.1) ≤
          max (layConst65 (sLayPt ℓ Pt t h.1)) (layConst65 (sLayPt ℓ Pt u h.2)) := le_max_left _ _
      simp only [sLayPtCap, ndesSumCap, sLayPt, layConst65, layEnc, List.length_cons] at ih ⊢
      omega
  | .sum t u, h, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := sLayPtCap_cost_65 (capNat := capNat) hw u h.2 hn2 b
      have hc : layConst65 (sLayPt ℓ Pt u h.2) ≤
          max (layConst65 (sLayPt ℓ Pt t h.1)) (layConst65 (sLayPt ℓ Pt u h.2)) := le_max_right _ _
      simp only [sLayPtCap, ndesSumCap, sLayPt, layConst65, layEnc, List.length_cons] at ih ⊢
      omega
  | .list _, _, hn, _ => Bool.noConfusion hn
  | .tbl _, h, _, _ => h.elim

private theorem keep_regFp_regSt_local :
    ∀ i : Fin numRegs, (i = regFp ∨ i = regSt) →
      ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rintro i (rfl | rfl) <;> decide

/-- Tight `sLayPt_desFOKN_fpSt` (`67`-slope `ndesTD65`) on list-free `adm` types. -/
theorem sLayPt_desFOKN_fpSt_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (fun i => i = regFp ∨ i = regSt) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) :=
  ndes_desFOKN_65 (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha))
    ((noListLay_sLayPt_eq t (adm_noTbl t ha)).trans hnl) hw M p o hb
    regC regQ regT regX (fun i => i = regFp ∨ i = regSt) _ nwRegs_regC_regQ regX_ne_regHp
    keep_regFp_regSt_local
    (fun _ v ⟨hbs, hvf⟩ => ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hc


/-- **Tight `67`-slope `DesFOKN` wrapper** around `sLayPtDesCodeCap` on list-free `adm` types. -/
theorem sLayPt_desFOKN_clamp_tight {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hcapNat : Fits w capNat)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCodeCap w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLenCap w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) := by
  intro pre bs v ⟨y, hbs, hfit, hv⟩
  subst hbs hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w regC regQ)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest
    ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).code_length (o + 8))
  rw [show o + 8 + (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).len =
    o + (8 + (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).len) by omega] at hbL
  obtain ⟨gD, hD⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t (adm_noTbl t ha) ha
    (o + 8) y hfit hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  have hbd : (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).alloc y +
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).time y +
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length + w + 16 ≤
      ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length := by
    have hcost := sLayPtCap_cost_65 (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw t (adm_noTbl t ha)
      hnl y
    unfold ndesTD65
    omega
  let Pre := DesFPreN w hb regC regQ regT
    (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length)
    pre (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y)
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w regC regQ)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w regC regQ) o hbP).mono'
      (fun c hpre => by
        obtain ⟨hoff, -, -, hin, -, -, hfit'⟩ := hpre
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w)
          (pre.length + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length)
        have h2 := Nat.div_le_div_right (c := w)
          (Nat.le_add_right pre.length
            (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length)
        refine nwP_safe hw nwRegs_regC_regQ c (fits_mono hfit' ?_) (fits_mono hfit' (by omega))
        rw [hoff]; omega)
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p
      (o + (8 + (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).len))
      1 (fun _ => True) (execs [.load regX rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load regX rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ :=
      nwP_facts (w := w) nwRegs_regC_regQ c
    obtain ⟨hoff, -, hW, hin, -, -, hfit'⟩ := hpre
    rw [hplen, List.length_append] at hin
    have hdiv := div_le_wordsFor (w := w)
      (pre.length + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length)
    have hsp := div_split hw pre.length
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length
    have hmod := Nat.mod_lt pre.length hw
    have h2 := Nat.div_le_div_right (c := w)
      (Nat.le_add_right pre.length
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length)
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1, rC1, rSB1]
      exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
    · rw [rC1, rSB1, rR1]; omega
    · rw [rR1, rHp1]; omega
    · rw [rC1, rSB1]; exact fits_mono hfit' (by omega)
    · rw [rHp1]; exact fits_mono hfit' (by omega))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hQF : Computational.Proofs.WordRAM.Compile.MacroExtDet.QFree
      (sLayPtDesCodeCap w hw capNat t (adm_noTbl t ha) o) :=
    (qfree_nwP w regC regQ).append
      (((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).qfree _).append
        (qfree_lit rfl))
  have hNQ := noQ_of_block hc hQF
  rw [sLayPtDesCodeCap_length] at hNQ
  refine ⟨_, h2.mono (fun c hc' => hc') (fun c c' hcc hh => ?_) (by omega)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) nwRegs_regC_regQ c
  obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
  obtain ⟨mL, rLd, rLo⟩ := load_facts regX (gD (execs (nwP w regC regQ) c))
  obtain ⟨-, -, -, -, -, hbhp, -⟩ := hpre
  have hRR : (gD (execs (nwP w regC regQ) c)).data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load regX rR] (gD (execs (nwP w regC regQ) c))).data.regs regHp =
      c.data.regs regHp + 2 +
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).alloc y := by
    rw [rLo regHp (Ne.symm regX_ne_regHp), hHp, rHp1]
  refine ⟨?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega)
    rwa [rHp1, rR1] at this
  · rw [hHp']; omega
  · rw [hHp']; omega
  · intro a ha
    rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
  · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := keep_regFp i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]

end TightDes65

/-! ## 2. Tight `Phase.DesOK` (`67 * |encode q|`) and Arm-Split `SerNatOKP` (`96 * |bits r|`) -/

section TightPhaseCodecs

private theorem desFOK_assocSum_local {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len o' len' hb : Nat} {A B C : Ty S} {tD : Nat → Nat}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (ho' : o + len = o') (hlen' : len + 26 = len')
    (hD : DesFOK (spec := spec) w M enc p o len hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum (.sum A B) C) tD In)
    (hc : BlockAt p o' (Fig8PhaseCodecs.assocSumCode o'))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOK (spec := spec) w M enc p o len' hb regC regT regX
      (fun i => i = regFp ∨ i = regSt) (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  subst ho'; subst hlen'
  exact desFOK_assocSum hw hD hc hIn

private theorem assoc5Val_eq_local {α0 α1 α2 α3 α4 : Type}
    (x : ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4)) :
    assocSumVal (assocSumVal (assocSumVal x)) = assoc5Val x := by
  rcases x with (((q0 | q1) | q2) | q3) | q4 <;> rfl

private theorem assoc6Val_eq_local {α0 α1 α2 α3 α4 α5 : Type}
    (x : (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5)) :
    assocSumVal (assocSumVal (assocSumVal (assocSumVal x))) = assoc6Val x := by
  rcases x with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rfl

/-- Tight `Phase.DesOK` for `phaseDesAssoc5Code` on list-free `sumL5`. -/
theorem phaseDesAssoc5Code_desOK_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) = true)
    (hnl : tyNoList (sumL5 Q0 Q1 Q2 Q3 Q4) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR5 Q0 Q1 Q2 Q3 Q4).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL5 Q0 Q1 Q2 Q3 Q4).denote,
      assoc5Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL5 Q0 Q1 Q2 Q3 Q4) vL ∧
      4 + ndesTD65 (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) w bs.length + 78 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc5Code w hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc5Len w hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha)) hb T
      (sumR5 Q0 Q1 Q2 Q3 Q4) In := by
  let lD := sLayPtDesLen w hw (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest1
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha23⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha3⟩ := blockAt_app ha23 (assocSumCode_length _)
  have hF0 := desFOK_of_desFOKN_zero (spec := spec) hw h0
    (sLayPt_desFOKN_fpSt_tight (spec := spec) hw hPt (sumL5 Q0 Q1 Q2 Q3 Q4) ha hnl M p (o + 4) hb
      hdes)
  let In0 : List Bool → (sumL5 Q0 Q1 Q2 Q3 Q4).denote → Prop :=
    fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) (sumL5 Q0 Q1 Q2 Q3 Q4) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  have hF1 := desFOK_assocSum_local (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOK_assocSum_local (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOK_assocSum_local (spec := spec) hw (len' := 1 + lD + 78) (In' := In)
    (by omega) (by omega) hF2 ha3
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal vL),
        ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, ?_⟩
      rw [assoc5Val_eq_local, hEq])
  have hOut := hF3.toDesOK (spec := spec) (T := T - 3) hpro (Or.inr rfl)
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      omega)
  simpa only [phaseDesAssoc5Len, show 3 + (1 + lD + 78) = 4 + lD + 78 by omega,
    show 3 + (T - 3) = T by omega] using hOut

/-- Tight `Phase.DesOK` for `phaseDesAssoc6Code` on list-free `sumL6`. -/
theorem phaseDesAssoc6Code_desOK_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    (hnl : tyNoList (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      4 + ndesTD65 (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) w bs.length + 104 ≤ T)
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
    (sLayPt_desFOKN_fpSt_tight (spec := spec) hw hPt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) ha hnl M p (o + 4) hb
      hdes)
  let In0 : List Bool → (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop :=
    fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOK_assocSum_local (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOK_assocSum_local (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOK_assocSum_local (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3
    (fun _ _ h => h)
  have hF4 := desFOK_assocSum_local (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by omega) (by omega) hF3 ha4
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (assocSumVal vL)),
        ⟨assocSumVal (assocSumVal vL), ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [assoc6Val_eq_local, hEq])
  have hOut := hF4.toDesOK (spec := spec) (T := T - 3) hpro (Or.inr rfl)
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      omega)
  simpa only [phaseDesAssoc6Len, show 3 + (1 + lD + 104) = 4 + lD + 104 by omega,
    show 3 + (T - 3) = T by omega] using hOut

theorem fig8SmQL_layConst65_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    layConst65 (sLayPt ℓ Pt (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm)) ≤ 2000 := by
  rw [layConst65_sLayPt_eq _ _ fig8SmQL_adm]
  simp only [sLayPtC65]
  omega

theorem fig8SmDFQL_layConst65_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    layConst65 (sLayPt ℓ Pt (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)) ≤ 2000 := by
  rw [layConst65_sLayPt_eq _ _ fig8SmDFQL_adm]
  simp only [sLayPtC65]
  omega

/-- **Tight `67`-slope `Phase.DesOK` for `(fig8SmCodec ℓ Pt).Q` on `fig8SmCodecCode`.** -/
theorem fig8SmCodecCode_step_desOK_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2098 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodec ℓ Pt).Q o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodec ℓ Pt).Q) hb tD
      (fig8SmCodec ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t) :=
  phaseDesAssoc5Code_desOK_tight (spec := spec) hw hPt _ _ _ _ _ fig8SmQL_adm rfl M p o hb tD _
    (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, htBound⟩ := hQ t hqt
      have hlay := (fig8SmQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      have hC := fig8SmQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      refine ⟨fig8SmQLOfQ t, hvR ▸ assoc5Val_fig8SmQLOfQ t, hbs.trans hlay, ?_, ?_⟩
      · exact valFitsW_of_natLeavesFit_and_len (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm)
          (fig8SmQLOfQ t) (natLeavesFit_fig8SmQLOfQ t hnf) (by rwa [← hlay])
      · dsimp only [ndesTD65]
        dsimp only [fig8SmQL] at hC
        rw [hbs]
        omega)
    htD3 hc

/-- **Tight `67`-slope `Phase.DesOK` for `(fig8SmCodecDF ℓ Pt).Q` on `fig8SmDFCodecCode`
(reusable directly by `OuterDFSlice`).** -/
theorem fig8SmDFCodecCode_step_desOK_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2124 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodecDF ℓ Pt).Q o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodecDF ℓ Pt).Q) hb tD
      (fig8SmCodecDF ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t) :=
  phaseDesAssoc6Code_desOK_tight (spec := spec) hw hPt _ _ _ _ _ _ fig8SmDFQL_adm rfl M p o hb tD _
    (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, htBound⟩ := hQ t hqt
      have hlay := (fig8SmDFQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      have hC := fig8SmDFQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      refine ⟨fig8SmDFQLOfQ t, hvR ▸ assoc6Val_fig8SmDFQLOfQ t, hbs.trans hlay, ?_, ?_⟩
      · exact valFitsW_of_natLeavesFit_and_len (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)
          (fig8SmDFQLOfQ t) (natLeavesFit_fig8SmDFQLOfQ t hnf) (by rwa [← hlay])
      · dsimp only [ndesTD65]
        dsimp only [fig8SmDFQL] at hC
        rw [hbs]
        omega)
    htD3 hc

/-- Arm-split step bound for `fig8SmRSerCode`: `48 * |bits r|` (`96 * |bits r|` after `2 *`) on
arms 0 and 1, and `(9 * w + 160) * |bits r|` only on arm 2 (`.cr`). -/
@[expose] def fig8SmRTSerBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (r : (fig8SmCodec ℓ Pt).R.denote) : Nat :=
  match r with
  | .inl ct? =>
      2 * (11 + (48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length + 512))
  | .inr (.inl rr?) =>
      2 * (11 + (48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length + 512))
  | .inr (.inr st?) =>
      2 * (11 + ((9 * w + 160) *
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length + 512))

theorem fig8SmRTSer_time_le_arm0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl ct?) ≤
      48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length + 512 := by
  have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fig8CtT) rfl
    [true] ct?
  have hc : flatTimeConst (Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) [true] ≤ 450 := by
    simp only [flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    omega
  have hnav : (navCode ([] : List Bool)).length = 1 := rfl
  dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI, Fig8PhaseCodecs.flatNSer]
  rw [hnav]
  omega

theorem fig8SmRTSer_time_le_arm1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (rr? : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inr (.inl rr?)) ≤
      48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length + 512 := by
  have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.opt (smRrT (.prod lpubT PlainT))) rfl ([true] ++ [true]) rr?
  have hc : flatTimeConst (Ty.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
      ([true] ++ [true]) ≤ 500 := by
    simp only [flatTimeConst, navCode, navSteps, navStep, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    omega
  have hnav0 : (navCode ([] : List Bool)).length = 1 := rfl
  have hnav1 : (navCode ([] ++ [true])).length = 3 := rfl
  dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI, Fig8PhaseCodecs.flatNSer]
  rw [hnav0, hnav1]
  omega

/-- **Arm-split `SpkExtCode.SerNatOKP` for `fig8SmRSerCode`** (`96 * |bits r|` on arms 0/1,
`(18 * w + 320) * |bits r|` only on `.cr` arm 2). -/
theorem fig8SmRSerCode_serNatOKP_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : (fig8SmCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ r, P r → fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ tS)
    (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  serNatOKP_of_nwTSer4Code (spec := spec) hw (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w)
    (fun r hr => by
      have hb := htS r hr
      rcases r with ct? | (rr? | st?)
      · have h0 := fig8SmRTSer_time_le_arm0 (ℓ := ℓ) (Pt := Pt) w ct?
        dsimp only [fig8SmRTSerBound] at hb
        omega
      · have h1 := fig8SmRTSer_time_le_arm1 (ℓ := ℓ) (Pt := Pt) w rr?
        dsimp only [fig8SmRTSerBound] at hb
        omega
      · have h2 := fig8SmRTSer_time_le (ℓ := ℓ) (Pt := Pt) w (.inr (.inr st?))
        dsimp only [fig8SmRTSerBound] at hb
        omega)
    hc

end TightPhaseCodecs

/-! ## 3. Answer-Cap-Evaluated `PrimOKC` and Tight `QueryCode`s -/

section TightQueryCodecs

open Classical OracleComp in
private theorem guardRun_queryThen_clamp_local {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} (A A₀ : AnsPred I) (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ a, A g x a → A₀ g x a ∧ clamp a = a)
    {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_bind, Option.elimM,
    OptionT.run_lift]
  refine bind_congr (fun a => ?_)
  by_cases ha : A g x a
  · obtain ⟨ha₀, hcl⟩ := hA_imp a ha
    simp [ha, ha₀, hcl]
    rfl
  · simp [ha]
    rfl

private theorem queryTailN_clamp_local {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    {rawT : Ty S}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (v : rawT.denote)
    (hA₀ : A₀ g x a)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (Computational.Proofs.WordRAM.Compile.Prims.storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun c _ => by simp [hA₀]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hG1 h3
    (fun c _ _ _ h => by
      obtain ⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ := h
      refine Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N_safe _ (by omega)
        (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit))
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12 hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ :=
        Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N_exec (gG c)
      refine ⟨?_, ?_, ?_, ?_, hb0, ?_, ?_⟩
      · rw [hQ3, hQ, hQ0]
      · rw [hT3, hT, hQ, hQ0, hTl]; omega
      · rw [hM3, hC3, hm, hC, ← hsplit]; exact hW
      · rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega
      · rw [hHp3, hC, hT]; omega
      · rw [hHp3, hC, hT, hTl]; exact hFit)
  have h4 := straight_spec (spec := wireSpec I) w M p
    (Computational.Proofs.WordRAM.Compile.Prims.storeSlot regX regD dst) _ hS4
  have h1234 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h123 h4
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩, -, -, -, -, -, -, hK⟩ := h
      obtain ⟨-, -, -, -, hFp3, -⟩ :=
        Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_
      rw [hK _ hKfp, hFp3, hfp]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit)
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_
    (by simp [qSeg3N, Computational.Proofs.WordRAM.Compile.Prims.storeSlot])⟩
  rintro c c' - ⟨⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ :=
    Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ :=
    Computational.Proofs.WordRAM.Compile.QueryG.qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], ?_, ?_, ?_, ?_⟩
  · rw [hHp4]; rw [hHp3, hC, hT] at hle; omega
  · rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega
  · rw [hHp4, hM4, hfp3, Function.update_self]
    exact Computational.Proofs.WordRAM.Compile.Prims.Repr_update w enc (Or.inl (by omega)) _ _ _ hR
  · intro i hi hne
    rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]

open Classical in
/-- **Answer-cap-evaluated `queryPrimOKN_clamp`:** evaluates `tD` at `capAns x` (bounding only the
answer suffix `bs.length ≤ capAns x`) rather than `L x` (the full `query ++ answer` length). -/
theorem queryPrimOKN_clamp_cap {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L capAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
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
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (clamp x a) ∧ bs.length ≤ capAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) := by
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]
    simpa using hdec x
  refine ⟨codeQueryN_length hlS hlG hlD, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (capAns (envHead ρ)) + 12, fun _ _ => le_rfl, ?_⟩⟩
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
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD))
      (Computational.Proofs.WordRAM.Compile.Prims.storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD (capAns x) + 12 := ⟨_, rfl⟩
  rw [← hY]
  let qEncG := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
  let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A₀ g x a →
      In bs (clamp x a) ∧ bs.length ≤ capAns x ∧ aEncG a = qEncG ++ bs := fun a =>
    if ha : A₀ g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A₀ g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
        (TailPre w (aEncG a) qEncG hb dst (tD (bsf a).length))
        (fun c c' => c' = gK c ∧
          TailPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst (tD (bsf a).length) c c')
        (tG (aEncG a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := by
    intro a
    by_cases ha : A₀ g x a
    · obtain ⟨hIn, -, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN_clamp_local hw g x a (clamp x a) ha (hG₀ p _ hBG) hB3 hKD
        (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A₀ g x a → (aEncG a).length ≤ L x := fun a ha => hL x a ha
  have hbsL : ∀ a, A₀ g x a → (bsf a).length ≤ capAns x := fun a ha => (hbsf a ha).2.1
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c
          (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, _⟩ := framePre_head hc
      obtain ⟨_, _, _, _, _, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      refine ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], ?_⟩
      rw [hC]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit)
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
    exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hF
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
  have hok : ∀ c a, PreQ c → A₀ g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha
    obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    exact ⟨Computational.Proofs.WordRAM.Compile.Phase.fits_mono
        (show (aEncG a).length ≤ _ by omega) hF,
      Computational.Proofs.WordRAM.Compile.Phase.fits_mono
        (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega) hF⟩
  have hK : ∀ a, A₀ g x a → JSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
      (TailPre w (aEncG a) qEncG hb dst (tD (bsf a).length))
      (fun qc v c' => v = clamp x a ∧ c' = gK a qc ∧
        TailPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst (tD (bsf a).length) qc c')
      (tG (L x) + 4 + tD (capAns x) + 3) (fun c => pure (some (clamp x a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet (clamp x a) (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha)
    have := hmD (hbsL a ha)
    omega
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A₀ g x a →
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
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono
        (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega) hF
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; exact hfd
    · rw [hne c a regC (by decide)]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono
        (show c.data.regs regC + (aEncG a).length + tD (bsf a).length ≤ _ by omega) hF
  have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A₀ g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T',
      runIn (spec := wireSpec I) w M p (o + (4 + lS) + 1) (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) T'
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro c a hpc hc ha₀ hok' T'
    obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨_, hGB⟩ := hG₀ p _ hBG g x a (spec := wireSpec I)
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha₀]))
      (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T'
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact hok'.2
    · rw [hne c a regQ (by decide)]; exact hQ
  have ht : ∀ c a, PreQ c → A₀ g x a → 1 + wordsFor w (c.data.regs regQ) +
      (packBits w (aEncG a)).length + (tG (L x) + 4 + tD (capAns x) + 3) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD (capAns x) + 3) := by
    intro c a hc ha
    obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEncG a)
    have := hLa a ha
    omega
  have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen
    (spec := wireSpec I) (o := o + (4 + lS)) (lK := lG + 4 + lD + 3)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A₀ g x a) hok hK
    hpre hbad
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]; omega)
    ht
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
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
    exact guardRun_queryThen_clamp_local A A₀ g x (clamp x) (hA_imp x)
      (fun a => gK a (queryCfg (spec := wireSpec I) w
        (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha₀, -, hva, hc₂, hTP⟩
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
    have h1 := hLa a ha₀
    have h2 := hbsL a ha₀
    have h3 := hmD h2
    have h4 : (packBits w qEncG).length ≤ tS x := by rw [← hwslen]; exact hwsl
    refine ⟨?_, mem_gsupp_query A g x (clamp x a) (hA_clamp x a ha₀)⟩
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

/-- Tag-local `PrimOKC` on `sLayPtDesCode` evaluating `ndesTD` at `cap` (answer suffix cap) instead
of `Lx = |query| + cap`. -/
theorem sessTag_primOKC_at_cap {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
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
    (hno : Computational.Proofs.WordRAM.Native.SessQuerySer.layNoNatTag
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
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hnoPt : Computational.Proofs.WordRAM.Native.SessQuerySer.layNoNatTag
      (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) = true :=
    (layNoNatTag_sLayPt (J_base.cod g) (adm_noTbl _ ha)).trans hno
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  exact queryPrimOKN_clamp_cap
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) v ∧
        Fits w bs.length)
    hw0 (g : J_re.Tag) (fun _ y => y)
    (fun x y hy => ⟨(hAg x y).mp hy, rfl⟩)
    (fun x y hy0 => (hAg x y).mpr hy0)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (J_base.cod g) (adm_noTbl _ ha))
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
    (fun p o hb hblk =>
      Computational.Proofs.WordRAM.Native.SessLayPt.sLayPt_desFOKN_of_fits hw0 hPt (J_base.cod g)
        ha hnoPt M p o hb hblk)
    (fun x y hy0 =>
      ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
       ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) (adm_noTbl _ ha) y).symm,
        fits_mono hcap hy0⟩,
       hy0,
       sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy0 => by
      have hsp := sessWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
        (BitCodec.encode (B.toQ g x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left hy0 _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w)

/-- Tag-local `PrimOKC` on `sLayPtDesCodeCap` with tight `67 * cap` (`ndesTD65`) on list-free
challenger tags and `ndesTD ... cap` on list-bearing challenger tags. -/
theorem sessTag_primOKC_capNat_tight {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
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
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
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
    let tDes := if tyNoList (J_base.cod g) = true then
        ndesTD65 (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
      else
        ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) := by
  intro J_base B J_re BR tDes
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  have hlayPt : ∀ x y,
      primAddAnsBits (B.toQ g x) (B.ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y :=
    fun x y => (hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) hnt y).symm
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  by_cases hnl : tyNoList (J_base.cod g) = true
  · dsimp only [tDes]
    simp only [hnl]
    exact queryPrimOKN_clamp_cap
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
      (In := fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
        Fits w bs.length ∧
        v = clampNat capNat (J_base.cod g) hnt y)
      hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
      (fun x y hy =>
        let ⟨hy0, _, hnl'⟩ := (hAg x y).mp hy
        ⟨hy0, clampNat_eq_self (J_base.cod g) hnt y hnl'⟩)
      (fun x y hy0 => by
        refine (hAg x (clampNat capNat (J_base.cod g) hnt y)).mpr ⟨?_, ?_, ?_⟩
        · dsimp only [sessWireAnsA] at hy0 ⊢
          rw [hlayPt x (clampNat capNat (J_base.cod g) hnt y)]
          rw [hlayPt x y] at hy0
          exact le_trans (layEnc_clampNat_length_le (J_base.cod g) hnt y) hy0
        · have hfit : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y).length := by
            dsimp only [sessWireAnsA] at hy0
            rw [hlayPt x y] at hy0
            exact fits_mono hcap hy0
          exact valFitsW_clampNat hcapNat (J_base.cod g) hnt y hfit
        · exact natLeavesLt_clampNat capNat (J_base.cod g) hnt y)
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
      serKeepN_regFp_regQ rfl
      (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
      (fun n ws x ⟨hws, hn⟩ => by
        change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
          n = (BitCodec.encode (B.toQ g x)).length
        rw [← hbits x]; exact ⟨hws, hn⟩)
      hdec
      (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
      (fun p o hb hblk =>
        sLayPt_desFOKN_clamp_tight hw0 hcapNat hPt (J_base.cod g) ha hnl M p o hb hblk)
      (fun x y hy0 =>
        ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
          ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩,
          hy0,
          sessWire_pair_split hSplitW hI g x y⟩)
      (fun x y hy0 => by
        have hsp := sessWire_pair_split hSplitW hI g x y
        change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
          (BitCodec.encode (B.toQ g x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hy0 _)
      (fun _ _ _ => le_rfl)
      (ndesTD65_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
  · dsimp only [tDes]
    simp only [hnl]
    exact queryPrimOKN_clamp_cap
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
      (In := fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
        Fits w bs.length ∧
        v = clampNat capNat (J_base.cod g) hnt y)
      hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
      (fun x y hy =>
        let ⟨hy0, _, hnl'⟩ := (hAg x y).mp hy
        ⟨hy0, clampNat_eq_self (J_base.cod g) hnt y hnl'⟩)
      (fun x y hy0 => by
        refine (hAg x (clampNat capNat (J_base.cod g) hnt y)).mpr ⟨?_, ?_, ?_⟩
        · dsimp only [sessWireAnsA] at hy0 ⊢
          rw [hlayPt x (clampNat capNat (J_base.cod g) hnt y)]
          rw [hlayPt x y] at hy0
          exact le_trans (layEnc_clampNat_length_le (J_base.cod g) hnt y) hy0
        · have hfit : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y).length := by
            dsimp only [sessWireAnsA] at hy0
            rw [hlayPt x y] at hy0
            exact fits_mono hcap hy0
          exact valFitsW_clampNat hcapNat (J_base.cod g) hnt y hfit
        · exact natLeavesLt_clampNat capNat (J_base.cod g) hnt y)
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
      serKeepN_regFp_regQ rfl
      (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
      (fun n ws x ⟨hws, hn⟩ => by
        change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
          n = (BitCodec.encode (B.toQ g x)).length
        rw [← hbits x]; exact ⟨hws, hn⟩)
      hdec
      (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
      (fun p o hb hblk =>
        Fig8ChallCodecs.sLayPt_desFOKN_clamp hw0 hcapNat hPt (J_base.cod g) ha M p o hb hblk)
      (fun x y hy0 =>
        ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
          ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩,
          hy0,
          sessWire_pair_split hSplitW hI g x y⟩)
      (fun x y hy0 => by
        have hsp := sessWire_pair_split hSplitW hI g x y
        change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
          (BitCodec.encode (B.toQ g x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hy0 _)
      (fun _ _ _ => le_rfl)
      (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)

/-- Primitive-tag entry evaluating `ndesTD` at `cap` (keeping `gQ`, `lQ`, `rQ` definitionally
equal to `mkSessPrimTagCode` / `mkSessPrimTagCodePt`). -/
@[expose] def primTagXQCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w cap : ℕ)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) : ℕ :=
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  let codT := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g
  let Lx := (BitCodec.encode (B.toQ g x)).length + cap
  2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt codT hcod) w cap + 12

/-- Tight `mkSessQueryCodeOfChal` with `gQ`, `lQ`, `rQ` definitionally equal to
`mkSessQueryCodeOfChal` and `XQ` evaluating primitive-answer `ndesTD` at `cap`. -/
@[expose] def mkSessQueryCodeOfChal_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let base := mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI w hw0 cap chalQC
  let xq : (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        primTagXQCap hI w cap (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        primTagXQCap hI w cap (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        primTagXQCap hI w cap (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        primTagXQCap hI w cap (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        primTagXQCap hI w cap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        primTagXQCap hI w cap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          primTagXQCap hI w cap
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          fun _ => 0
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        primTagXQCap hI w cap (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => chalQC.XQ g₀
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

/-- **Universal primitive-tag `QueryCodeOKOn` for `mkSessQueryCodeOfChal_cap`.** -/
theorem mkSessQueryCodeOfChal_cap_okOn_at {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt]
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
      (reSampQC f (mkSessQueryCodeOfChal_cap hI w hw0 cap chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
  · exact nomatch h
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
        (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc PK _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc))
        (symCod_adm o) (by cases o <;> rfl)
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (symCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inr o)), h⟩)
        (fun x y => hAprim _ x y (fun _ hc => nomatch hc))
        (grpCod_adm o) (by cases o <;> rfl)
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (grpCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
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
          (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩)
            (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
            (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
  · have ho : spqrOpFlat o = true := hU
    dsimp only [reSampQC, mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal]
    simp only [ho, ↓reduceDIte]
    exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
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
        (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M
          (.inr (.inl ⟨.base .pt, h⟩))
          (fun x y => hAprim _ x y (fun _ hc => nomatch hc)) rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · exact hChal g₀

/-- Tight all-tag `mkSessQueryCodeAll` (including `.spqr .spqrChainAddEpoch` for `OuterDFSlice`),
with `gQ`, `lQ`, `rQ` definitionally equal to `mkSessQueryCodeAll` and `XQ` evaluating
primitive-answer `ndesTD` at `primCap`. -/
@[expose] def mkSessQueryCodeAll_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (primCap : ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let base := mkSessQueryCodeAll (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI w hw0 primCap chalQC
  let xq : (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        primTagXQCap hI w primCap (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        primTagXQCap hI w primCap (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        primTagXQCap hI w primCap (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        primTagXQCap hI w primCap (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        primTagXQCap hI w primCap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        primTagXQCap hI w primCap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          primTagXQCap hI w primCap
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              primTagXQCap hI w primCap
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        primTagXQCap hI w primCap (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => chalQC.XQ g₀
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

/-- **Universal all-tag `QueryCodeOKOn` for `mkSessQueryCodeAll_cap`.** -/
theorem mkSessQueryCodeAll_cap_ok {ℓ w primCap B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hprimCap : Fits w primCap)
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
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hAprimL : ∀ g₁ x y, A (.inl g₁) x y ↔ sessWireAnsA hI primCap (.inl g₁) x y)
    (hAprimR : ∀ g₂ x y, A (.inr (.inl g₂)) x y ↔ sessWireAnsA hI primCap (.inr (.inl g₂)) x y)
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll_cap hI w hw0 primCap chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) _
  · exact nomatch h
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) (hAprimL _) rfl rfl
        (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc PK _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) (hAprimL _)
        (symCod_adm o) (by cases o <;> rfl)
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (symCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inr o)), h⟩) (hAprimL _)
        (grpCod_adm o) (by cases o <;> rfl)
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (grpCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) (hAprimL _) rfl rfl
        (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · cases o with
    | decEncCheck =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) (hAprimL _) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) (hAprimL _) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC, mkSessQueryCodeAll_cap, mkSessQueryCodeAll]
      simp only [ho, ↓reduceDIte]
      exact PrimOKC.mono_time
        (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
          (.inl ⟨.inr o, h⟩) (hAprimL _) (spqrCod_adm o) (by cases o <;> rfl)
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (fun _ y => (spqrCod_layEnc o _ y).symm))
        (fun _ => Nat.le_add_left _ _)
    · have ho' : o = .spqrChainAddEpoch := by
        cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      exact PrimOKC.mono_time
        (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) (hAprimL _)
          (spqrCod_adm .spqrChainAddEpoch) rfl
          (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact PrimOKC.mono_time
        (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
          (.inr (.inl ⟨.base .pt, h⟩)) (hAprimR _) rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · exact hChal.chal_ok g₀

/-- Closed all-tag `RedGenOK1` at `B = 35` for `mkSessQueryCodeAll_cap`. -/
theorem sessRedGenOK1_allTags_cap {ℓ w primCap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hprimCap : Fits w primCap)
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
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hAprimL : ∀ g₁ x y, A (.inl g₁) x y ↔ sessWireAnsA hI primCap (.inl g₁) x y)
    (hAprimR : ∀ g₂ x y, A (.inr (.inl g₂)) x y ↔ sessWireAnsA hI primCap (.inr (.inl g₂)) x y)
    (chalQC : QueryCode I)
    (hChal : ChalTargetPrimOK (w := w) (B := 35)
      (Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64) hI A chalQC RAMMacros.none)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessUnliftedOpB o = true) R) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (mkSessQueryCodeAll_cap hI w hw0 primCap chalQC)))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  intro hw0 f
  have hAllU : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {Γ' : List (Ty S')} {t' : Ty S'} (cm : Comp O' I' Γ' t'),
      QueriesIn (fun _ : I'.Tag => True) cm := by
    intro _ _ _ _ _ _ _ cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => trivial
    | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | foldM _ _ _ _ ih => exact ih
    | consumeFirstM _ _ _ _ ih => exact ih
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 hI
    (mkSessQueryCodeAll_cap hI w hw0 primCap chalQC)
    (fun _ => True)
    R hOps
    ⟨hAllU _, hAllU _, hAllU _⟩
    (mkSessQueryCodeAll_cap_ok hw0 hprimCap hPt hLawful hSplitW hI A hAprimL hAprimR chalQC
      RAMMacros.none hChal)

/-- Tight challenger `QueryCode` for `ckaTargetIface` (`CkaG Pt`), keeping `gQ`, `lQ`, `rQ`
definitionally equal to `ckaSessQueryCode`. -/
@[expose] def ckaSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  let baseChal := Fig8ExtCode.mkNativeChalQueryCode (ckaWireBij ℓ Pt) ckaCod_adm w hw0 cap
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
  let chal : QueryCode (ckaTargetIface ℓ Pt) :=
    { gQ := baseChal.gQ, lQ := baseChal.lQ, rQ := baseChal.rQ,
      XQ := fun g₀ x =>
        let S0 := ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let Lx := (BitCodec.encode (.inr ((ckaWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((ckaTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (ckaCod_adm g₀))) w cap +
          12 }
  mkSessQueryCodeOfChal_cap (ckaWireBij ℓ Pt) w hw0 cap chal

theorem ckaSessQueryCode_tight_okOn {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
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
      (reSampQC f (ckaSessQueryCode_tight w hw0 cap)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_cap_okOn_at hw0 hcap hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) (fun _ _ _ _ => Iff.rfl) _ M fun g₀ => ?_
  refine PrimOKC.mono_time
    (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hPt (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split
      (ckaWireBij ℓ Pt) M (.inr (.inr g₀)) (fun _ _ => Iff.rfl)
      (ckaCod_adm g₀) (by cases g₀ <;> rfl)
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  rcases g₀ with _ | _ | _ | _ | _
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .send) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .sendBad) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .chall) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .receive) _ y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV
      (sLay_ckaSt_layEnc _) y).symm

theorem fig8RedGenOK1_cka_tight {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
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
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessWireAnsA (ckaWireBij ℓ Pt) cap)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_tight w hw0 cap)))
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (ckaWireBij ℓ Pt)
    (ckaSessQueryCode_tight w hw0 cap)
    (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (ckaSessQueryCode_tight_okOn hw0 hcap hLawfulPt hPt RAMMacros.none)

/-- Tight challenger `QueryCode` for `prngTargetIface` (`PrngG Pt`), keeping `gQ`, `lQ`, `rQ`
definitionally equal to `prngSessQueryCode`. -/
@[expose] def prngSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  let baseChal := Fig8ExtCode.mkNativeChalQueryCode (prngWireBij ℓ Pt) prngCod_adm w hw0 cap
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
  let chal : QueryCode (prngTargetIface ℓ Pt) :=
    { gQ := baseChal.gQ, lQ := baseChal.lQ, rQ := baseChal.rQ,
      XQ := fun g₀ x =>
        let S0 := prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let Lx := (BitCodec.encode (.inr ((prngWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((prngTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (prngCod_adm g₀))) w
            cap + 12 }
  mkSessQueryCodeOfChal_cap (prngWireBij ℓ Pt) w hw0 cap chal

theorem prngSessQueryCode_tight_okOn {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt]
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
      (reSampQC f (prngSessQueryCode_tight w hw0 cap)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_cap_okOn_at hw0 hcap hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) (fun _ _ _ _ => Iff.rfl) _ M fun g₀ => ?_
  refine PrimOKC.mono_time
    (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
      prngG_sigma_split (prngWireBij ℓ Pt) M (.inr (.inr g₀)) (fun _ _ => Iff.rfl)
      (prngCod_adm g₀) (by cases g₀ <;> rfl)
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  rcases g₀ with _ | _ | _ | _
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .process) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrng) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrf) _ y).symm
  · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .corr) _ y).symm

theorem fig8RedGenOK1_prng_tight {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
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
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode_tight w hw0 cap)))
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (prngWireBij ℓ Pt)
    (prngSessQueryCode_tight w hw0 cap)
    (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (prngSessQueryCode_tight_okOn hw0 hcap hLawfulPt hPt RAMMacros.none)

private theorem fsHdrAns_layEnc_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, Native.DesComb.layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
    rfl
  rcases g₀ with _ | _ | _ | _ | _ | _
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.lctT) _ ReductionDsl.lctOfV
      (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.lctT) _ ReductionDsl.lctOfV
      (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.fsSendStT) _
      ReductionDsl.fsSendStOfV (sLay_fsSendSt_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt)
      (msgT := .prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)
      (adm_noTbl (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT) rfl)
      (fun (ss, rs) => (ReductionDsl.fsSendStOfV ss, ReductionDsl.fsRecvStOfV rs))
      (fun ⟨ss, rs⟩ => by
        rw [sLay, Native.DesComb.layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]
        rfl) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.fsRrT (.prod lpubT PlainT))
      _ (ReductionDsl.fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.fsRrT (.prod lpubT PlainT))
      _ (ReductionDsl.fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm

/-- Tight challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`): `67 * capTag g₀` on all 5
list-free tags (`.send`, `.chall`, `.crS`, `.dl`, `.ij`) and `ndesTD ... (capTag .cr)` on `.cr`. -/
@[expose] def fsChalQC_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode (fsaeadHeaderIface ℓ Pt) :=
  let base := fsChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ,
    XQ := fun g₀ x =>
      let S0 := fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
      let codT := (fsaeadHeaderIface ℓ Pt).cod g₀
      let hnt := adm_noTbl _ (fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
      let Lx := (BitCodec.encode (.inr (fsHdrToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + capTag g₀
      let tDes := if tyNoList codT = true then
          ndesTD65 (sLayPt ℓ Pt codT hnt) w (capTag g₀)
        else
          ndesTD (sLayPt ℓ Pt codT hnt) w (capTag g₀)
      2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12 }

@[expose] def fsSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fsaeadHeaderWireBij ℓ Pt) w hw0 capPrim
    (fsChalQC_tight w hw0 capTag capNat)

theorem fsChalQC_tight_ok {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat) (fsChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec
    let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
    exact PrimOKC.mono_time
      (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
        (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl)
        (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
        (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
        (fsHdrAns_layEnc_local g₀))
      (fun _ => Nat.le_add_left _ _)

theorem fsSessQueryCode_tight_okOn {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fsChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_tight w hw0 capPrim capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_cap_okOn_at hw0 hcapPrim hPt hL fsG_sigma_split
    (fsaeadHeaderWireBij ℓ Pt) (fsChalAnsA_at_prim capTag) (fsChalQC_tight w hw0 capTag capNat) M
    (fsChalQC_tight_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

theorem fig8RedGenOK1_fs_tight {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapPrim : Fits w capPrim)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_tight w hw0 capPrim capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fsaeadHeaderWireBij ℓ Pt)
    (fsSessQueryCode_tight w hw0 capPrim capTag capNat)
    (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (fsSessQueryCode_tight_okOn hw0 hcapPrim hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

private theorem fig8SmAns_layEnc_ne_cr_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt g₀ x)) (Fig8WireBij.fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, Native.DesComb.layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
    rfl
  cases g₀ with
  | tr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
        (sLay_fig8Ct_layEnc _) y).symm
  | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
        (sLay_fig8Ct_layEnc _) y).symm
  | dl =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | cr => exact absurd rfl hne

/-- Tight challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`): `67 * capTag g₀` (`ndesTD65`) on
`.tr`, `.ch`, `.dl`, `.ij` and `(f8ChalQC_at ...).XQ .cr` on `.cr` (`0 * n` slope). -/
@[expose] def f8ChalQC_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  let base := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let xq : (g₀ : SMTag) → ((fig8SmIface ℓ Pt).dom g₀).denote → ℕ
    | .tr => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .tr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .tr
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .tr) hnt) w (capTag .tr) + 12
    | .ch => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .ch x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .ch
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .ch) hnt) w (capTag .ch) + 12
    | .dl => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .dl x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .dl
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .dl) hnt) w (capTag .dl) + 12
    | .ij => fun x =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .ij x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .ij
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .ij) hnt) w (capTag .ij) + 12
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

@[expose] def f8SessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_tight w hw0 capTag capNat)

theorem f8ChalQC_tight_ok {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_at w capPrim capTag capNat) (f8ChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec
    let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    cases g₀ with
    | tr =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapTag .tr) hcapNat hPt hL fig8G_sigma_split
            (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr .tr))
            (fig8Cod_adm_ne_cr .tr (by decide)) (fun _ _ => Iff.rfl)
            (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
            (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .tr)
            (fig8SmAns_layEnc_ne_cr_local .tr (by decide)))
          (fun _ => Nat.le_add_left _ _)
    | ch =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapTag .ch) hcapNat hPt hL fig8G_sigma_split
            (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr .ch))
            (fig8Cod_adm_ne_cr .ch (by decide)) (fun _ _ => Iff.rfl)
            (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
            (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ch)
            (fig8SmAns_layEnc_ne_cr_local .ch (by decide)))
          (fun _ => Nat.le_add_left _ _)
    | dl =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapTag .dl) hcapNat hPt hL fig8G_sigma_split
            (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr .dl))
            (fig8Cod_adm_ne_cr .dl (by decide)) (fun _ _ => Iff.rfl)
            (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
            (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .dl)
            (fig8SmAns_layEnc_ne_cr_local .dl (by decide)))
          (fun _ => Nat.le_add_left _ _)
    | ij =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapTag .ij) hcapNat hPt hL fig8G_sigma_split
            (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr .ij))
            (fig8Cod_adm_ne_cr .ij (by decide)) (fun _ _ => Iff.rfl)
            (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
            (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ij)
            (fig8SmAns_layEnc_ne_cr_local .ij (by decide)))
          (fun _ => Nat.le_add_left _ _)
    | cr =>
        exact (Fig8ChallCodecs.f8ChalQC_at_ok (B := B) (capPrim := capPrim) hw0 hcapTag hcapNat
          hLawfulPt hPt M).chal_ok .cr


/-! ### Definitional `QueryW` / `QueryL` / `QueryR` Transfer for `fsSessQueryCode_tight` and
`f8SessQueryCode_tight` -/

private theorem mkSessQueryCodeOfChal_cap_fields {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (c1 c2 : QueryCode I) (hg : c1.gQ = c2.gQ) (hl : c1.lQ = c2.lQ) (hr : c1.rQ = c2.rQ) :
    (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c1).gQ =
      (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c2).gQ ∧
    (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c1).lQ =
      (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c2).lQ ∧
    (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c1).rQ =
      (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c2).rQ := by
  refine ⟨funext ?_, funext ?_, funext ?_⟩ <;>
  · rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · rfl
    · rfl
    · rfl
    · rfl
    · cases o <;> rfl
    · rfl
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · rfl
    · dsimp only [mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal]
      first | exact congrFun hg g₀ | exact congrFun hl g₀ | exact congrFun hr g₀

theorem fsSessQueryCode_tight_queryW {ℓ w capPrim capNat N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapPrim : capPrim ≤ N) (hcapTag : ∀ g₀, capTag g₀ ≤ N) (hcapNat : capNat ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_tight w hw0 capPrim capTag capNat)) := by
  have h := fsSessQueryCode_at_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capTag := capTag) hw0 hwN h512 hPtN hℓN hcapPrim hcapTag hcapNat
  obtain ⟨hg, hl, hr⟩ := mkSessQueryCodeOfChal_cap_fields (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_tight w hw0 capTag capNat) (fsChalQC_at w hw0 capTag capNat) rfl rfl rfl
  refine ⟨fun g => ?_⟩
  have hg' := congrFun hg g
  have hl' := congrFun hl g
  have hr' := congrFun hr g
  dsimp only [reSampQC, fsSessQueryCode_tight, fsSessQueryCode_at] at hg' hl' hr' ⊢
  rw [hg', hl', hr']
  exact h.1 g

theorem fsSessQueryCode_tight_queryL {ℓ w capPrim capNat C_L : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (fsSessQueryCode_tight w hw0 capPrim capTag capNat))) := by
  have h := fsSessQueryCode_at_queryL (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := capPrim)
    (capNat := capNat) (capTag := capTag) hw0 hC
  obtain ⟨-, hl, -⟩ := mkSessQueryCodeOfChal_cap_fields (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_tight w hw0 capTag capNat) (fsChalQC_at w hw0 capTag capNat) rfl rfl rfl
  refine ⟨fun g => ?_⟩
  have hl' := congrFun hl g
  have hAt := h.1 g
  dsimp only [reSampQC, clampQueryCode, fsSessQueryCode_tight, fsSessQueryCode_at] at hl' hAt ⊢
  rw [hl']
  exact hAt

theorem fsSessQueryCode_tight_queryR {ℓ w capPrim capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_tight w hw0 capPrim capTag capNat)) := by
  have h := fsSessQueryCode_at_queryR (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := capPrim)
    (capNat := capNat) (capTag := capTag) hw0 hC
  obtain ⟨-, -, hr⟩ := mkSessQueryCodeOfChal_cap_fields (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_tight w hw0 capTag capNat) (fsChalQC_at w hw0 capTag capNat) rfl rfl rfl
  refine ⟨fun g => ?_⟩
  have hr' := congrFun hr g
  have hAt := h.1 g
  dsimp only [reSampQC, fsSessQueryCode_tight, fsSessQueryCode_at] at hr' hAt ⊢
  rw [hr']
  exact hAt

theorem f8SessQueryCode_tight_queryW {ℓ w capPrim capNat N : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapPrim : capPrim ≤ N) (hcapTag : ∀ g₀, capTag g₀ ≤ N) (hcapNat : capNat ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCode_tight w hw0 capPrim capTag capNat)) := by
  have h := f8SessQueryCode_at_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capTag := capTag) hw0 hwN h512 hPtN hℓN hcapPrim hcapTag hcapNat
  obtain ⟨hg, hl, hr⟩ := mkSessQueryCodeOfChal_cap_fields (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight w hw0 capTag capNat) (f8ChalQC_at w hw0 capTag capNat) rfl rfl rfl
  refine ⟨fun g => ?_⟩
  have hg' := congrFun hg g
  have hl' := congrFun hl g
  have hr' := congrFun hr g
  dsimp only [reSampQC, f8SessQueryCode_tight, f8SessQueryCode_at] at hg' hl' hr' ⊢
  rw [hg', hl', hr']
  exact h.1 g

theorem f8SessQueryCode_tight_queryL {ℓ w capPrim capNat C_L : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (f8SessQueryCode_tight w hw0 capPrim capTag capNat))) := by
  have h := f8SessQueryCode_at_queryL (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := capPrim)
    (capNat := capNat) (capTag := capTag) hw0 hC
  obtain ⟨-, hl, -⟩ := mkSessQueryCodeOfChal_cap_fields (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight w hw0 capTag capNat) (f8ChalQC_at w hw0 capTag capNat) rfl rfl rfl
  refine ⟨fun g => ?_⟩
  have hl' := congrFun hl g
  have hAt := h.1 g
  dsimp only [reSampQC, clampQueryCode, f8SessQueryCode_tight, f8SessQueryCode_at] at hl' hAt ⊢
  rw [hl']
  exact hAt

theorem f8SessQueryCode_tight_queryR {ℓ w capPrim capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hC : 32 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCode_tight w hw0 capPrim capTag capNat)) := by
  have h := f8SessQueryCode_at_queryR (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := capPrim)
    (capNat := capNat) (capTag := capTag) hw0 hC
  obtain ⟨-, -, hr⟩ := mkSessQueryCodeOfChal_cap_fields (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight w hw0 capTag capNat) (f8ChalQC_at w hw0 capTag capNat) rfl rfl rfl
  refine ⟨fun g => ?_⟩
  have hr' := congrFun hr g
  have hAt := h.1 g
  dsimp only [reSampQC, f8SessQueryCode_tight, f8SessQueryCode_at] at hr' hAt ⊢
  rw [hr']
  exact hAt

end TightQueryCodecs

end Computational.Proofs.WordRAM.Session.Fig8TightCodecs
