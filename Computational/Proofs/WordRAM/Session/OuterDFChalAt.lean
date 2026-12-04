/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import sLayPtDesCodeCap, crPostExpr, fig8CrRawT, fsCapNat, and fig8CapNat appear in per-tag QueryCode signatures
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import mkSessQueryCodeAll appears in all-tag per-tag QueryCode signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap  -- proof-setup: allow-public-import df_gsuppFiniteAll_of_wire_cr and dfDefault_chalAns support per-tag Fig8DFG simulation glue
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Per-Tag Answer Caps (`*_at`) and `bPost = 35` `.cr` Tightening for `OuterDFSlice` (`OuterDFChalAt`)

**Not trusted.** Provides per-tag challenger answer predicates (`fsChalAnsA_at`, `fig8ChalAnsA_at`,
`dfChalAnsA_at`) and per-tag native challenger `QueryCode`s (`fsChalQC_at`, `f8ChalQC_at`,
`dfChalQC_at`, plus `fsSessQueryCode_at`, `f8SessQueryCode_at`, `dfSessQueryCode_at`,
`f8SessQueryCodeAll_at`, `dfSessQueryCodeAll_at`) at tight `.cr` post-processing multiplier
`bPost w := if w ≤ 192 then 35 else w + 28`:

1. **`bPost` & `queryPrimOKN_post_bPost` (§1)**:
   tightens `codeQueryNPost`'s expression-compiler multiplier from `w + 28` to `35` on `w ≤ 192`
   via `compileExpr_ok` (`23 * w + 30 ≤ 128 * 35`).
2. **Per-tag `FsG` kit (`fsChalAnsA_at`, `fsChalQC_at`, `fsSessQueryCode_at`) (§2)**:
   decouples `capPrim` (`18 * ℓ + 2 ^ 23`) on the 32 primitive tags from `capTag : FSAEADTag → ℕ`
   (`fsAnsCap ℓ q n`) on the 6 challenger tags, discharging `sharedWF_fs_imp_fsChalAnsA_at`,
   `fsDefault_chalAns_at`, `fs_gsuppFiniteAll_at`, `fsChalQC_at_ok`, `fsSessQueryCode_at_okOn`,
   `fig8RedGenOK1_fs_at`, `fsSessQueryCode_at_queryR`, and `fsSessQueryCode_at_extRC`.
3. **Per-tag `Fig8G` kit (`fig8ChalAnsA_at`, `f8ChalQC_at`, `f8SessQueryCode_at`, `f8SessQueryCodeAll_at`) (§3)**:
   per-tag `SMTag → ℕ` caps (`fig8AnsCap ℓ q n`) with `bPost w = 35` on `.cr`.
4. **Per-tag `Fig8DFG` kit (`dfChalAnsA_at`, `dfChalQC_at`, `dfSessQueryCode_at`, `dfSessQueryCodeAll_at`) (§4)**:
   per-tag `SMTagDF → ℕ` caps (`fig8DFAnsCap ℓ q n`) so `.cr` uses `capTag .cr = 2 ^ 28 * (q + 2)`
   with `0 * n` slope and `bPost w = 35`, discharging `sharedWF_df_imp_dfChalAnsA_at`,
   `dfDefault_chalAns_at`, `df_gsuppFiniteAll_at`, `dfChalQC_at_ok`, `dfSessQueryCode_at_okOn`,
   `dfSessQueryCodeAll_at_ok`, `fig8RedGenOK1_df_at`, `sessRedGenOK1_fig8DF_at`, and `QueryR` / `ExtRC`
   witnesses (`C_R = 12`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMProgram packBits wordsFor writeWords)
open ReductionDsl (BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface Ops PlainT PtT
  SMTag SMTagDF Sig Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT fig8CtOfV fig8CtT
  fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV
  fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT smRrDec smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK blockAt_cast compileExpr
  compileExpr_ok exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Repr ValFitsW
  exprFitsW guardRun numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_update SafeAll execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (JSpec.queryThen PrimOKC.mono_time TailPost
  TailPre envHead envHead_cons framePre_head mem_gsupp_query qSeg1 qSeg1_exec qSeg1_length
  qSeg1_safe qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_fsG_sigma lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm
  sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc
  sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr fsaeadHeaderChalSer
  fsaeadHeaderChalSer_bits_inr lawful_wireBij_domCodec length_lt_layEncList regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
  mkSessQueryCodeOfChal_queryR sessBaseExtCodeC_extRC)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampCr clampCrRaw clampNat
  clampNat_eq_self codeQueryNPost codeQueryNPost_length crPostExpr emptyLoopBase_extOK emptyOps
  fig8CapNat fig8ChalAnsA fig8Cod_adm_ne_cr fig8CrRawStT fig8CrRawT fig8CrRawT_adm fig8DFChalAnsA
  fig8DFCod_adm_ne_cr fsCapNat fsChalAnsA layEnc_clampNat_length_le natLeavesLt_clampNat ofCrRaw
  ofCrRawSt sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp
  sessTag_primOKC_capNat sharedWF_df_imp_fig8DFChalAnsA sharedWF_f8_imp_fig8ChalAnsA
  sharedWF_fs_imp_fsChalAnsA toCrRaw toCrRawSt valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK fig8DFG_sigma_split
  fig8G_sigma_split fig8ToSessOps_redOps fig8UnliftedOpB fsG_sigma_split mkSessQueryCodeOfChal
  mkSessQueryCodeOfChal_okOn_at pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits reSampQC
  reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC sessFlatTag sessPureExtCode
  sessRedGenOK1_of_queryCodeOKOn sessUnliftedOpB sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsBack fig8AnsFwd fig8DFAnsBack
  fig8DFAnsFwd fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsBack fsHdrAnsFwd fsHdrToQ
  fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap
  sharedWF_df sharedWF_f8 sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (mkSessQueryCodeAll_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  mkSessQueryCodeAll_ok sessRedGenOK1_allTags)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (dfDefault_chalAns
  df_gsuppFiniteAll_of_wire_cr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8Default_chalAns
  f8_gsuppFiniteAll_of_wire_cr fsDefault_chalAns)

namespace Computational.Proofs.WordRAM.Session.OuterDFChalAt

/-! ## §1. Tight `.cr` Post-Processing Multiplier `bPost w` & `queryPrimOKN_post_bPost` -/

section TightPostPrimOKC

/-- Tight `.cr` post-processing multiplier (`35` on `w ≤ 192`, `w + 28` above `192`). -/
@[expose] def bPost (w : ℕ) : ℕ :=
  if w ≤ 192 then 35 else w + 28

theorem bPost_ge_28 (w : ℕ) : 28 ≤ bPost w := by unfold bPost; split_ifs <;> omega

theorem bPost_w_ok (w : ℕ) : 23 * w + 30 ≤ 128 * bPost w := by unfold bPost; split_ifs <;> omega

open Classical in
private theorem guardRun_queryThen_clamp {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (A A₀ : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) (clamp : (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ a, A g x a → A₀ g x a ∧ clamp a = a) {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr (fun a => ?_)
  by_cases ha : A g x a
  · obtain ⟨ha₀, hcl⟩ := hA_imp a ha
    simp [ha, ha₀, hcl]
    rfl
  · simp [ha]
    rfl

private theorem queryTailN_clamp {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ} {rawT : Ty S}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (v : rawT.denote) (hA₀ : A₀ g x a)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst)) (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3) (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun c _ => by simp [hA₀]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have h12 := det_seq hG1 h3
    (fun c _ _ _ h => by
      obtain ⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ := h
      exact qSeg3N_safe _ (by omega) (fits_mono (by omega) hFit))
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := det_seq h12 hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩, -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      refine ⟨?_, ?_, ?_, ?_, hb0, ?_, ?_⟩
      · rw [hQ3, hQ, hQ0]
      · rw [hT3, hT, hQ, hQ0, hTl]; omega
      · rw [hM3, hC3, hm, hC, ← hsplit]; exact hW
      · rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega
      · rw [hHp3, hC, hT]; omega
      · rw [hHp3, hC, hT, hTl]; exact hFit)
  have h4 := straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4
  have h1234 := det_seq h123 h4
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩, -, -, -, -, -, -, hK⟩ := h
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_
      rw [hK _ hKfp, hFp3, hfp]
      exact fits_mono (by omega) hFit)
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], ?_, ?_, ?_, ?_⟩
  · rw [hHp4]; rw [hHp3, hC, hT] at hle; omega
  · rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega
  · rw [hHp4, hM4, hfp3, Function.update_self]
    exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR
  · intro i hi hne
    rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]

private def TailPrePost (w : ℕ) (eP eQ : List Bool) (hb dst room tDb TPost : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb (dst + 1) (tDb + TPost + 6) c ∧ c.data.regs regFp + dst + room ≤ hb

private def TailPostPost {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (v : t.denote) (eP : List Bool) (hb dst room tDb TPost : ℕ) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧
    c.data.regs regHp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ c.data.regs regC + eP.length + (tDb + TPost + 6) ∧
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
    ∀ i, i < c.data.regs regHp → (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
      c'.data.mem i = c.data.mem i

private theorem queryTailN_post {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD lPost hb dst room TPost : ℕ}
    {tG tD : ℕ → ℕ} {rawT : Ty S} (hw : 0 < w) (hroom : 3 ≤ room) (g : I.Tag)
    {ePost : Expr (emptyOps S) [rawT] (I.cod g)}
    (x : (I.dom g).denote) (a vOut : (I.cod g).denote) (vRaw : rawT.denote) (hA₀ : A₀ g x a)
    (hvFit : ValFitsW w enc rawT vRaw) (heFit : exprFitsW w enc ePost (.cons vRaw .nil))
    (heVal : ePost.eval (.cons vRaw .nil) = vOut)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)))
    (hPost : ExprOK w M enc p (oG + (lG + 4 + lD + 3)) lPost ePost [dst + 1] (dst + 2) (room - 2) (fun _ => TPost))
    (hFin : BlockAt p (oG + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst))
    (eP eQ bs : List Bool) (hIn : In bs vRaw) (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG ((lG + 4 + lD + 3) + lPost + 6)
        (TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
        (fun c c' => c' = gK c ∧ TailPostPost w enc (I.cod g) vOut eP hb dst room (tD bs.length) TPost c c')
        ((tG eP.length + 4 + tD bs.length + 3) + TPost + 6)
        (fun c => pure (some (gK c))) := by
  obtain ⟨gK1, hK1⟩ := queryTailN_clamp (dst := dst + 1) hw g x a vRaw hA₀ hG hS3 hKfp hD hS4
    eP eQ bs hIn heP heQ hsplit
  have hK1' := block_mono hK1 (Pre' := TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
    (Post' := fun c c' => c' = gK1 c ∧ (TailPrePost w eP eQ hb dst room (tD bs.length) TPost c ∧
        TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c c'))
    (fun c _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, fits_mono (by omega) h7⟩)
    (fun _ _ _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, hc, hTP⟩) le_rfl
  obtain ⟨gE, hEB⟩ := hPost (.cons vRaw .nil) hb (spec := wireSpec I)
  dsimp only at hEB
  have hFP_c1 : ∀ c : RAMCfg numRegs, TailPrePost w eP eQ hb dst room (tD bs.length) TPost c →
      TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c (gK1 c) →
      FramePre w enc (.cons vRaw .nil) [dst + 1] hb (dst + 2) (room - 2) TPost (gK1 c) := by
    intro c ⟨⟨_, _, _, hb0, hbhp, _, hFit⟩, hwin⟩ ⟨hfp1, hle1, hle1', hR1, _⟩
    refine ⟨⟨?_, trivial⟩, ?_, hb0, ?_, ?_, ?_, ⟨hvFit, trivial⟩⟩
    · rw [hfp1]; exact hR1
    · intro o' ho'; simp at ho'; omega
    · rw [hfp1]; omega
    · omega
    · exact fits_mono (by omega) hFit
  have h12 := seq_det hK1' hEB (fun c _ hc ⟨_, hTP⟩ => ⟨hFP_c1 c hc hTP, heFit⟩)
  have hFinB := straight_spec (spec := wireSpec I) w M p (copyFin (dst + 2) dst) _ hFin
  rw [copyFin_length] at hFinB
  have hFinB' : BlockSpec (spec := wireSpec I) w M p (oG + ((lG + 4 + lD + 3) + lPost)) 6
      (SafeAll w (copyFin (dst + 2) dst))
      (fun c c' => c' = execs (copyFin (dst + 2) dst) c ∧ True) 6
      (fun c => pure (some (execs (copyFin (dst + 2) dst) c))) := by
    rw [show oG + ((lG + 4 + lD + 3) + lPost) = oG + (lG + 4 + lD + 3) + lPost by omega]
    exact hFinB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl
  have h123 := seq_det h12 hFinB' (fun c _ hc ⟨⟨_, hTP⟩, _, hDisc⟩ =>
    (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).1)
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by omega)⟩
  rintro c c₃ - hc - ⟨rfl, ⟨⟨_, hTP⟩, _, hDisc⟩, _⟩
  have hFP1 := hFP_c1 c hc hTP
  have hFinP := (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom hFP1 hDisc).2
  rw [copyFin_length, heVal] at hFinP
  obtain ⟨⟨_, _, hcC, _, _, _, _⟩, hwin⟩ := hc
  obtain ⟨hfp1, hle1, hle1', _, hmem1⟩ := hTP
  obtain ⟨hfp2, hle2, hle2', _, hmem2⟩ := hDisc
  obtain ⟨hfp3, hle3, hle3', hmem3, hR3⟩ := hFinP
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfp3, hfp2, hfp1]
  · omega
  · omega
  · rw [hfp2, hfp1] at hR3; exact hR3
  · intro i hi hout
    rw [hmem3 i (by omega) (by rw [hfp2, hfp1]; omega)]
    rw [hmem2 i (by omega) (by rw [hfp1]; omega)]
    exact hmem1 i (by omega) (by omega)

open Classical in
/-- `PrimOKC` for `codeQueryNPost` at tight multiplier `bPost w` (`35` on `w ≤ 192`). -/
theorem queryPrimOKN_post_bPost {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote) (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a) (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x → ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) → AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop} (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧ BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bPost w * ePost.cost
    PrimOKC (O := O) w M enc A (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6)
      (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by
  intro E0 lPost rPost TPost
  have hGenPost : GenOK w M enc (bPost w) (compileExpr w E0 ePost) lPost rPost (exprExtra E0 ePost) ePost :=
    compileExpr_ok E0 (emptyLoopBase_extOK (bPost_ge_28 w)) (bPost_ge_28 w) (bPost_w_ok w) ePost
  obtain ⟨hlP, tPost, htPost, okPost⟩ := hGenPost
  have htPostLe : ∀ ρ : Env [rawT], tPost ρ ≤ TPost := by
    intro ρ
    cases ρ with
    | cons v ρ0 =>
        cases ρ0
        have h1 := htPost (.cons v .nil)
        rw [heZero v] at h1
        omega
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]
    simpa using hdec x
  refine ⟨codeQueryNPost_length hlS hlG hlD hlP, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) +
    L (envHead ρ) + tG (L (envHead ρ)) + tD (L (envHead ρ)) + 12 + TPost + 6, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hr hblk ρ hb
  have hroom3 : 3 ≤ room := le_trans (Nat.le_max_left _ _) hr
  have hroomP : rPost ≤ room - 2 := by
    have := le_trans (Nat.le_max_right _ _) hr
    omega
  cases ρ with
  | cons x ρ' =>
  simp only [envHead_cons]
  let l1 := lS + lG + lD + 12
  simp only [codeQueryNPost] at hblk
  have hB1q : BlockAt p o (codeQueryN serC guardC desC lS lG offs (dst + 1) o) := hblk.left.left
  have hBP : BlockAt p (o + l1) (compileExpr w E0 ePost [dst + 1] (dst + 2) (o + l1)) :=
    blockAt_cast _ hblk.left.right (by rw [codeQueryN_length hlS hlG hlD])
  have hBF : BlockAt p (o + l1 + lPost) (copyFin (dst + 2) dst) :=
    blockAt_cast _ hblk.right (by simp [codeQueryN_length hlS hlG hlD, hlP]; omega)
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hB1q
  rw [hoG] at hB1q
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hB1q.left.left.left.left.left.left
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hB1q.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hB1q.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
    hB1q.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hB1q.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hB1q.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)) :=
    blockAt_cast _ hB1q.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  have hoL1 : o + (4 + lS) + 1 + (lG + 4 + lD + 3) = o + l1 := by omega
  have hPostOK : ExprOK w M enc p (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) lPost ePost
      [dst + 1] (dst + 2) (room - 2) (fun _ => TPost) := by
    rw [hoL1]
    exact ExprOK.mono_time (okPost p [dst + 1] (dst + 2) (room - 2) (o + l1) hroomP hBP) htPostLe
  have hBF' : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst) := by
    rw [hoL1]; exact hBF
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6 := ⟨_, rfl⟩
  rw [← hY]
  let qEncG := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
  let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A₀ g x a → In bs (rawClamp x a) ∧
      aEncG a = qEncG ++ bs := fun a =>
    if ha : A₀ g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A₀ g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) ((lG + 4 + lD + 3) + lPost + 6)
        (TailPrePost w (aEncG a) qEncG hb dst room (tD (bsf a).length) TPost)
        (fun c c' => c' = gK c ∧
          TailPostPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tD (bsf a).length) TPost c c')
        ((tG (aEncG a).length + 4 + tD (bsf a).length + 3) + TPost + 6)
        (fun c => pure (some (gK c))) := by
    intro a
    by_cases ha : A₀ g x a
    · obtain ⟨hIn, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN_post hw hroom3 g x a (clamp x a) (rawClamp x a) ha
        (hRawFit x a ha) (hPostFit x a ha) (hPostEval x a ha)
        (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 hPostOK hBF' _ _ _ hIn rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A₀ g x a → (aEncG a).length ≤ L x := fun a ha => hL x a ha
  have hbsL : ∀ a, A₀ g x a → (bsf a).length ≤ L x := fun a ha => by
    have h1 := congrArg List.length (hbsf a ha).2
    have h2 := hLa a ha
    simp only [List.length_append] at h1
    omega
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := det_seq (block_mono hH1 (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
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
      rw [hC]
      exact fits_mono (by omega) hfit)
  have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c))
    (block_mono hH (fun _ _ h => h) (Post' := fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y c ∧
          SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c'))
      (fun _ _ _ hc _ h => ⟨h.2.1, hc, h.2.2⟩) le_rfl)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = qEncG.length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w qEncG).length ∧
      (packBits w qEncG).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst + room ≤ hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
  have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
    intro c hc
    obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    exact fits_mono (by omega) hF
  have hin : ∀ c, PreQ c → ∃ rest, queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc
    obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec'⟩ := hOut' _ _ _ hO
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hwsl]
    refine ⟨rest, ?_⟩
    unfold queryIn
    rw [hm, unpackWords_writeWords_take _ _ _ hwf]
    exact hdec'
  have hok : ∀ c a, PreQ c → A₀ g x a → queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha
    obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    exact ⟨fits_mono (show (aEncG a).length ≤ _ by omega) hF,
      fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega) hF⟩
  have hK : ∀ a, A₀ g x a → JSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) ((lG + 4 + lD + 3) + lPost + 6)
      (TailPrePost w (aEncG a) qEncG hb dst room (tD (bsf a).length) TPost)
      (fun qc v c' => v = clamp x a ∧ c' = gK a qc ∧
        TailPostPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tD (bsf a).length) TPost qc c')
      ((tG (L x) + 4 + tD (L x) + 3) + TPost + 6) (fun c => pure (some (clamp x a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet (clamp x a) (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha)
    have := hmD (hbsL a ha)
    omega
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A₀ g x a →
      TailPrePost w (aEncG a) qEncG hb dst room (tD (bsf a).length) TPost
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) := by
    intro c a _ hc ha
    obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    have h3 := hmD (hbsL a ha)
    refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]
      exact fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by omega) hF
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; omega
    · rw [hne c a regC (by decide)]
      exact fits_mono
        (show c.data.regs regC + (aEncG a).length + (tD (bsf a).length + TPost + 6) ≤ _ by omega) hF
    · rw [hne c a regFp (by decide)]; exact hfd
  have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A₀ g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T',
      runIn (spec := wireSpec I) w M p (o + (4 + lS) + 1) (o + (4 + lS) + 1 + ((lG + 4 + lD + 3) + lPost + 6)) T'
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
      (packBits w (aEncG a)).length + ((tG (L x) + 4 + tD (L x) + 3) + TPost + 6) ≤
        1 + tS x + L x + ((tG (L x) + 4 + tD (L x) + 3) + TPost + 6) := by
    intro c a hc ha
    obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEncG a)
    have := hLa a ha
    omega
  have hQT := JSpec.queryThen (spec := wireSpec I) (o := o + (4 + lS)) (lK := (lG + 4 + lD + 3) + lPost + 6)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A₀ g x a) hok hK hpre hbad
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
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
    refine (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, ?_⟩, ?_, ?_, ?_, h0, ?_, ?_, ?_⟩
    · rw [hm, hC1, hM1, hhp']
    · rw [hn]
    · rw [hcur, hC1, hhp', hwslen]
    · rw [← hwslen]; exact hwsl
    · rw [hhp']; exact hbhp
    · rw [hfp]; exact hwin
    · rw [hhp']; exact hfit')
  rw [show (lS + lG + lD + 12) + lPost + 6 = 4 + lS + (1 + ((lG + 4 + lD + 3) + lPost + 6)) by omega]
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ ?_⟩
  · simp only [obind_pure_some]
    exact guardRun_queryThen_clamp A A₀ g x (clamp x) (hA_imp x)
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
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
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
    · intro i hi hout
      rw [hTbelow i (by rw [hqhp, hhp']; exact hi) (by rw [hqfp, hfp]; exact hout)]
      show writeWords _ _ _ i = _
      rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm, writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]
  · rw [hY]; omega

/-- Build the challenger `QueryCode I` with a per-tag wire-answer bit-length cap `capTag g₀`. -/
@[expose] def mkNativeChalQueryCodeCap_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true) (w : ℕ) (hw0 : 0 < w) (capTag : I.Tag → ℕ) (capNat : ℕ)
    (chalSer : (g₀ : I.Tag) → NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) : QueryCode I where
  gQ g₀ := codeQueryN (nwSerCode (chalSer g₀) regX) (pqLenGuardBlk (capTag g₀))
    (sLayPtDesCodeCap w hw0 capNat (I.cod g₀) (adm_noTbl _ (hadm g₀))) (5 + (chalSer g₀).len + 5) 5
  lQ g₀ := (5 + (chalSer g₀).len + 5) + 5 +
    sLayPtDesLenCap w hw0 capNat (I.cod g₀) (adm_noTbl _ (hadm g₀)) + 12
  rQ _ := 1
  XQ g₀ x :=
    let Lx := (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length + capTag g₀
    2 * (5 + (chalSer g₀).time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) w Lx + 12

end TightPostPrimOKC

/-! ## §2. Per-Tag `FsG` Challenger Kit (`fsChalAnsA_at`, `fsChalQC_at`, `fsSessQueryCode_at`) -/

section FsPerTag

private theorem fsHdrAns_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x)) (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
    rfl
  rcases g₀ with _ | _ | _ | _ | _ | _
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
      (sLay_fsSendSt_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
      (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
      (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
      (fun ⟨ss, rs⟩ => by
        rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]
        rfl) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT)) _
      (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT)) _
      (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm

/-- Per-tag `AnsPred` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` (`capPrim` on primitive tags,
`capTag g₀` on challenger tag `g₀`). -/
@[expose] def fsChalAnsA_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w capPrim : ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
  | .inl o, x, y => sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀) y ∧
        NatLeavesLt (capNat + 1) ((fsaeadHeaderIface ℓ Pt).cod g₀) y

theorem fsChalAnsA_at_prim {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (capTag : FSAEADTag → ℕ)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_fs_imp_fsChalAnsA_at {ℓ w n q capPrim : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (hcap : fsAnsCap ℓ q n g₀ ≤ capTag g₀) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (r : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g₀ x)) (hwf : sharedWF_fs Pt ℓ w n q (fsHdrToQ ℓ Pt g₀ x) r) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fsCapNat (.inr (.inr g₀)) x (fsHdrAnsBack ℓ Pt g₀ x r) :=
  sharedWF_fs_imp_fsChalAnsA g₀ hcap x r hwf

theorem fsDefault_chalAns_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : FSAEADTag → ℕ} (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) :=
  fsDefault_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem fs_gsuppFiniteAll_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (capTag : FSAEADTag → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fsChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .cs) (max (capTag .cr) (max (capTag .dl) (capTag .ij))))))
  intro α oa
  exact gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
    (A := fsChalAnsA_at w capPrim capTag capNat) (cap := capMax) hLawfulPt
    (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f (fun g x y hy => by
      rcases g with o | (s | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by dsimp only [capMax]; omega))
    oa

/-- Native challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`) with per-tag `capTag`. -/
@[expose] def fsChalQC_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode (fsaeadHeaderIface ℓ Pt) :=
  mkNativeChalQueryCodeCap_at (fsaeadHeaderWireBij ℓ Pt) fsaeadHeaderCod_adm w hw0 capTag capNat
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])

/-- Full `QueryCode` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def fsSessQueryCode_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  mkSessQueryCodeOfChal (fsaeadHeaderWireBij ℓ Pt) w hw0 capPrim (fsChalQC_at w hw0 capTag capNat)

theorem fsChalQC_at_ok {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat) (fsChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec
    let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
    exact PrimOKC.mono_time
      (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
        (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl)
        (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
        (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
        (fsHdrAns_layEnc g₀))
      (fun _ => Nat.le_add_left _ _)

theorem fsSessQueryCode_at_okOn {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fsChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_at w hw0 capPrim capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcapPrim hPt hL fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
    (fsChalAnsA_at_prim capTag) (fsChalQC_at w hw0 capTag capNat) M
    (fsChalQC_at_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

theorem fig8RedGenOK1_fs_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapPrim : Fits w capPrim)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_at w hw0 capPrim capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fsaeadHeaderWireBij ℓ Pt)
    (fsSessQueryCode_at w hw0 capPrim capTag capNat) (fun g => sessFlatTag g = true) (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (fsSessQueryCode_at_okOn hw0 hcapPrim hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

theorem fsSessQueryCode_at_queryR {ℓ w capPrim capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R) (capTag : FSAEADTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryR hw0 hC (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_at w hw0 capTag capNat) (fun _ => by change 1 + 2 ≤ C_R; omega)

end FsPerTag

/-! ## §3. Shared `.cr` Raw Post-Processor Helpers (`crPostExpr` Evaluation & `FitsW`) -/

section CrRawHelpers


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {S : Sig}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

omit [Zero Pt] in
private theorem sLay_list_map_layEnc {α : Type} [BitCodec α]
 {msgT : Ty (sSig)} (hm : msgT.NoTbl) (f : msgT.denote → α)
 (hf : ∀ m, layEnc (sEnc) (sLay ℓ Pt msgT hm) m = BitCodec.encode (f m)) :
    ∀ xs : List msgT.denote,
      layEnc (sEnc) (sLay ℓ Pt (.list msgT) hm) xs = BitCodec.encode (xs.map f)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm f hf xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hf x, ih]
      rfl

omit [Zero Pt] in
private theorem layEnc_sLay_none
 {t : Ty (sSig)} (h : (Ty.opt t).NoTbl) :
    layEnc (sEnc) (sLay ℓ Pt (.opt t) h) none = [false] := by
  simp [sLay, layEnc]

omit [Zero Pt] in
private theorem layEnc_sLay_some
 {t : Ty (sSig)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (sEnc) (sLay ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (sEnc) (sLay ℓ Pt t (show t.NoTbl from h)) x := by
  simp [sLay, layEnc]

omit [Zero Pt] in
private theorem layEnc_sLay_prod
 {t u : Ty (sSig)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (sEnc) (sLay ℓ Pt (.prod t u) h) x =
      layEnc (sEnc) (sLay ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
        layEnc (sEnc) (sLay ℓ Pt u (show u.NoTbl from h.2)) x.2 := by
  simp [sLay, layEnc]

private theorem fig8St_layEnc_toCrRaw
 (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none =>
      have hnone : toCrRaw (ℓ := ℓ) (Pt := Pt) none = none := rfl
      rw [hnone, layEnc_sLay_none (Pt := Pt)]
      rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT)
        (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hvr := sLay_list_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .opt fsRecvStT)
        (adm_noTbl (.opt fsRecvStT) rfl) (Option.map fsRecvStOfV)
        (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRecvStT)
          (adm_noTbl fsRecvStT rfl) fsRecvStOfV (sLay_fsRecvSt_layEnc _))
        ((List.range (tc + 1)).map vrTbl)
      rw [List.map_map] at hvr
      have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
      have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLay_some (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt)]
      have hp : layEnc (sEnc) (sLay ℓ Pt .bool trivial) p = BitCodec.encode p := by simp [sLay, layEnc]; rfl
      have hrk : layEnc (sEnc) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by simp [sLay, layEnc]; rfl
      have htc : layEnc (sEnc) (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc := by simp [sLay, layEnc]
      dsimp only
      rw [hp, hrk, hvs, hvr, hcka, hcur, htc]
      change true ::
          (BitCodec.encode (ReductionDsl.boolToParty p) ++ (BitCodec.encode rk ++
              (BitCodec.encode (vs?.map fsSendStOfV) ++ (BitCodec.encode
                  (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
                  (BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [encode_boolToParty]

private theorem layEncList_take_le (enc : (b : S.Base) → S.den b → List Bool)
 {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ => by simp [layEncList]
  | _ :: _, 0 => by simp [layEncList]
  | x :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList, List.length_cons, List.length_append]
      omega

private theorem range_map_getD_self {α : Type} (xs : List (Option α)) :
    (List.range xs.length).map (fun k => xs.getD k none) = xs := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem opt_noTbl {t : Ty S} (h : (Ty.opt t).NoTbl) : t.NoTbl := h
private theorem prod_noTbl_fst {t u : Ty S} (h : (Ty.prod t u).NoTbl) : t.NoTbl := h.1
private theorem prod_noTbl_snd {t u : Ty S} (h : (Ty.prod t u).NoTbl) : u.NoTbl := h.2
private theorem list_noTbl {t : Ty S} (h : (Ty.list t).NoTbl) : t.NoTbl := h

private theorem layEnc_sLayPt_some
 {t : Ty (sSig)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (sEnc) (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (sEnc) (sLayPt ℓ Pt t (opt_noTbl h)) x := by
  simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_prod
 {t u : Ty (sSig)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (sEnc) (sLayPt ℓ Pt (.prod t u) h) x =
      layEnc (sEnc) (sLayPt ℓ Pt t (prod_noTbl_fst h)) x.1 ++
        layEnc (sEnc) (sLayPt ℓ Pt u (prod_noTbl_snd h)) x.2 := by
  simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_list
 {t : Ty (sSig)} (h : (Ty.list t).NoTbl) (xs : List t.denote) :
    layEnc (sEnc) (sLayPt ℓ Pt (.list t) h) xs =
      layEncList (sEnc) (sLayPt ℓ Pt t (list_noTbl h)) xs := by
  simp [sLayPt, layEnc]

private theorem toCrRaw_clampCr_length_le {capNat : ℕ}
 (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw (clampCr capNat a))).length ≤
    (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length := by
  refine le_trans
    (b := (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntSend : (Ty.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))).NoTbl := hntRaw.2.2.1
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        list_noTbl (prod_noTbl_fst (prod_noTbl_snd (prod_noTbl_snd (prod_noTbl_snd (opt_noTbl hntRaw)))))
      let hntCka : (ckaStT (Pt := Pt)).NoTbl := hntRaw.2.2.2.2.1
      let hntPt : (Ty.opt (PtT (Pt := Pt))).NoTbl := hntRaw.2.2.2.2.2.1
      let vs' := clampNat capNat (.opt fsSendStT) hntSend vs?
      let vrList' := ((List.range (tc + 1)).map vrTbl).map (clampNat capNat (.opt fsRecvStT) hntRecv)
      let γv' := clampNat capNat ckaStT hntCka γv
      let cur' := clampNat capNat (.opt PtT) hntPt cur?
      let tc' := min tc capNat
      have hlen' : (vrList'.take (tc' + 1)).length = tc' + 1 := by simp [vrList', tc']
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) =
          vrList'.take (tc' + 1) := by
        have h0 := range_map_getD_self (vrList'.take (tc' + 1))
        rwa [hlen'] at h0
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (vs', (vrList'.take (tc' + 1), (γv', (cur', tc')))))) := by
        change some (p, (rk, (vs', ((List.range (tc' + 1)).map
            (fun k => (vrList'.take (tc' + 1)).getD k none), (γv', (cur', tc')))))) = _
        rw [hmap]
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs', (vrList', (γv', (cur', tc')))))) := rfl
      have htake := layEncList_take_le (sEnc) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv) vrList' (tc' + 1)
      rw [hLHS, hRHS]
      simp only [layEnc_sLayPt_some (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt), List.length_cons, List.length_append]
      omega

omit [BitCodec Pt] [Zero Pt] in
private theorem natLeavesLt_toCrRaw {B : ℕ}
 {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
 (ha : NatLeavesLt B (.opt fig8StT) a) :
    NatLeavesLt B fig8CrRawT (toCrRaw a) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := ha
      refine ⟨hp, hrk, hvs, ?_, hγ, hcur, htc⟩
      intro y hy
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
      exact hvr k

omit [BitCodec Pt] [Zero Pt] in
private theorem clampCr_eq_self {capNat : ℕ}
 (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
 (hnl : NatLeavesLt (capNat + 1) (.opt fig8StT) a)
 (hcr : ∀ yps, a.map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) :
    clampCr capNat a = a := by
  unfold clampCr clampCrRaw
  rw [clampNat_eq_self fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a) (natLeavesLt_toCrRaw hnl)]
  cases a with
  | none => rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hcr' := hcr _ rfl
      dsimp only [toCrRaw, ofCrRaw, toCrRawSt, ofCrRawSt, Option.map]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext k
      have htake : (((List.range (tc + 1)).map vrTbl).take (tc + 1)) = (List.range (tc + 1)).map vrTbl :=
        List.take_of_length_le (by simp)
      rw [htake]
      by_cases hk : k < tc + 1
      · have hlen : k < ((List.range (tc + 1)).map vrTbl).length := by simp [hk]
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hge : ((List.range (tc + 1)).map vrTbl).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        have hkgt : k > tc := by omega
        have hnone : (vrTbl k).map fsRecvStOfV = none := hcr' k hkgt
        cases hvk : vrTbl k with
        | none => rfl
        | some r => rw [hvk] at hnone; cases hnone

private theorem getD_mem_or_none {α : Type} :
    ∀ (xs : List (Option α)) (k : ℕ), xs.getD k none = none ∨ xs.getD k none ∈ xs
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr (List.Mem.head _)
  | _ :: xs, k + 1 =>
      match getD_mem_or_none xs k with
      | Or.inl h => Or.inl h
      | Or.inr h => Or.inr (List.Mem.tail _ h)

omit [Zero Pt] in
private theorem valFitsW_ofCrRaw
 {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
 (hr : ValFitsW w (sEnc) fig8CrRawT r) :
    ValFitsW w (sEnc) (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, ⟨_, hvr⟩, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k _ => ?_, hγ, hcur, htc⟩
      change ValFitsW w (sEnc) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

omit [BitCodec Pt] [Zero Pt] in
private theorem natLeavesLt_ofCrRaw {B : ℕ}
 {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
 (hr : NatLeavesLt B fig8CrRawT r) :
    NatLeavesLt B (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k => ?_, hγ, hcur, htc⟩
      change NatLeavesLt B (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

omit [BitCodec Pt] [Zero Pt] in
private theorem ofCrRaw_vR_gt_tcur
 (r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
 (yps : _) (hy : (ofCrRaw r).map fig8StOfV = some yps) :
    ∀ k > yps.tcur, yps.vR k = none := by
  cases r with
  | none => cases hy
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only [ofCrRaw, Option.map] at hy
      cases hy
      intro k hk
      have htc : (fig8StOfV (ofCrRawSt (p, (rk, (vs?, (vrList, (γv, (cur?, tc)))))))).tcur = tc :=
        rfl
      rw [htc] at hk
      have hge : (vrList.take (tc + 1)).length ≤ k := by
        have := List.length_take_le (tc + 1) vrList
        omega
      change (((vrList.take (tc + 1)).getD k none).map fsRecvStOfV) = none
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none, Option.map]

omit [BitCodec Pt] [Zero Pt] in
private theorem crPostExpr_exprExtra (cap : ℕ)
 (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote) :
    exprExtra (loopBase (emptyOps (sSig))) (crPostExpr cap) (.cons v .nil) = 0 := by
  cases v with
  | none => rfl
  | some s =>
      simp [crPostExpr, exprExtra, Expr.eval, Option.elim, foldrX_zero]

private theorem foldr_step_tbl {α : Type} : ∀ (xs : List (Option α)) (m : ℕ), xs.length ≤ m →
      xs.foldr (fun x (acc : ℕ × (ℕ → Option α)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
        (m, fun _ => none) =
      (m - xs.length, fun j => if m - xs.length ≤ j ∧ j < m then xs.getD (j - (m - xs.length)) none else none)
  | [], m, _ => by
      apply Prod.ext
      · simp
      · funext j
        dsimp only [List.foldr, List.length_nil]
        split
        · next h => omega
        · rfl
  | x :: xs, m, hle => by
      simp only [List.length_cons] at hle
      have ih := foldr_step_tbl xs m (by omega)
      simp only [List.foldr_cons, ih, List.length_cons]
      apply Prod.ext
      · omega
      · funext j
        dsimp only
        split
        · next hj =>
          split
          · have hsub : j - (m - (xs.length + 1)) = 0 := by omega
            rw [hsub]
            rfl
          · next h1 => omega
        · next hj =>
          split
          · next h2 =>
            split
            · have hsub : j - (m - (xs.length + 1)) = (j - (m - xs.length)) + 1 := by omega
              rw [hsub]
              rfl
            · next h2' => omega
          · next h2 =>
            split
            · next h2' => omega
            · rfl

omit [BitCodec Pt] [Zero Pt] in
private theorem crPostExpr_eval {cap : ℕ}
 (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
 (hlen : match v with
 | none => True
 | some (_, (_, (_, (vrList, (_, (_, tc)))))) => (vrList.take (tc + 1)).length ≤ cap) :
    (crPostExpr cap).eval (.cons v .nil) = ofCrRaw v := by
  cases v with
  | none => rfl
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at hlen
      let L := vrList.take (tc + 1)
      have htake : L.take cap = L := List.take_of_length_le hlen
      have hf := congrArg Prod.snd (foldr_step_tbl L L.length le_rfl)
      simp only [Nat.sub_self, Nat.zero_le, true_and, Nat.sub_zero] at hf
      have hf' : (L.foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
          (L.length, fun _ => none)).2 = fun k => L.getD k none := by
        rw [hf]
        funext k
        by_cases hk : k < L.length
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          have hge : L.length ≤ k := by omega
          simp [List.getD, List.getElem?_eq_none hge]
      have heval : (crPostExpr cap).eval (.cons (some (p, (rk, (vs?, (vrList, (γv, (cur?, tc))))))) .nil) =
            some (p, (rk, (vs?,
              (((L.take cap).foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
                  (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
                (L.length, fun _ => none)).2,
              (γv, (cur?, tc)))))) := rfl
      rw [heval, htake, hf']
      rfl

private theorem fits_one_of_pos (hw : 0 < w) : Fits w 1 := by
  unfold Fits
  have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

omit [Zero Pt] in
private theorem crPostExpr_fitsW {cap : ℕ}
 (hw0 : 0 < w) (hcap : Fits w cap)
 (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
 (htc : match v with
 | none => True
 | some (_, (_, (_, (_, (_, (_, tc)))))) => Fits w (tc + 1)) :
    exprFitsW w (sEnc) (crPostExpr cap) (.cons v .nil) := by
  have h1 : Fits w 1 := fits_one_of_pos hw0
  cases v with
  | none => exact ⟨trivial, trivial⟩
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at htc
      dsimp only [crPostExpr, exprFitsW, Expr.eval, Env.get]
      refine ⟨trivial, trivial, trivial, trivial, ⟨⟨⟨trivial, h1, htc⟩, trivial⟩,
        hcap, trivial, ⟨trivial, trivial⟩, fun _ _ _ =>
          ⟨⟨trivial, h1⟩, trivial, ⟨trivial, h1⟩, trivial⟩⟩,
        trivial, trivial, trivial⟩

private theorem crRaw_tc_and_len_le_cap {cap capNat : ℕ}
 {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
 (hlen : (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length ≤ cap) :
    (match clampCrRaw capNat a with
      | none => True
      | some (_, (_, (_, (vrList', (_, (_, tc')))))) =>
          (vrList'.take (tc' + 1)).length ≤ cap ∧ tc' + 1 ≤ cap) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        list_noTbl (prod_noTbl_fst (prod_noTbl_snd (prod_noTbl_snd (prod_noTbl_snd (opt_noTbl hntRaw)))))
      have hgt := length_lt_layEncList (enc := sEnc) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
        ((List.range (tc + 1)).map vrTbl)
      simp only [List.length_map, List.length_range] at hgt
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLayPt_some (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt)] at hlen
      dsimp only at hlen
      simp only [List.length_cons, List.length_append] at hlen
      have hlenL : (layEncList (sEnc) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
          ((List.range (tc + 1)).map vrTbl)).length ≤ cap := by omega
      have htc : (tc : ℕ) + 1 ≤ cap := le_trans (Nat.le_of_lt hgt) hlenL
      have htcLe : min (tc : ℕ) capNat + 1 ≤ cap :=
        le_trans (Nat.add_le_add_right (Nat.min_le_left (tc : ℕ) capNat) 1) htc
      change ((((List.range (tc + 1)).map vrTbl).map
          (clampNat capNat (.opt fsRecvStT) hntRecv)).take (min (tc : ℕ) capNat + 1)).length ≤ cap ∧
        min (tc : ℕ) capNat + 1 ≤ cap
      exact ⟨le_trans (List.length_take_le _ _) htcLe, htcLe⟩

private theorem crRaw_valFitsW_of_len {cap capNat : ℕ}
 (hcap : Fits w cap) (hcapNat : Fits w capNat)
 {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
 (hlen : (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length ≤ cap) :
    ValFitsW w (sEnc) fig8CrRawT (clampCrRaw capNat a) :=
  valFitsW_clampNat hcapNat fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a) (fits_mono hlen hcap)

private theorem crPost_fitsW_of_len {cap capNat : ℕ}
 (hw0 : 0 < w) (hcap : Fits w cap)
 {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
 (hlen : (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length ≤ cap) :
    exprFitsW w (sEnc) (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_fitsW hw0 hcap (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s =>
      rcases s with ⟨_, _, _, _, _, _, _⟩
      rw [hraw] at hbnd
      exact fits_mono hbnd.2 hcap

private theorem crPost_eval_of_len {cap capNat : ℕ}
 {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
 (hlen : (layEnc (sEnc) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length ≤ cap) :
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_eval (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s =>
      rcases s with ⟨_, _, _, _, _, _, _⟩
      rw [hraw] at hbnd
      exact hbnd.1

end AutoVars

end CrRawHelpers

/-! ## §4. Per-Tag `Fig8G` Challenger Kit (`fig8ChalAnsA_at`, `f8ChalQC_at`, `f8SessQueryCode_at`) -/

section Fig8PerTag

private theorem fig8SmAns_layEnc_ne_cr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt g₀ x)) (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
    rfl
  cases g₀ with
  | tr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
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

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIface ℓ Pt)` (`capPrim` on primitive tags,
`capTag g₀` on challenger tag `g₀`). -/
@[expose] def fig8ChalAnsA_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
  | .inl o, x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (capTag g₀) capNat (.inr (.inr g₀)) x y

theorem fig8ChalAnsA_at_prim {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_f8_imp_fig8ChalAnsA_at {ℓ w n q capPrim : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {capTag : SMTag → ℕ}
    (g₀ : SMTag) (hcap : fig8AnsCap ℓ q n g₀ ≤ capTag g₀) (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (r : (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g₀ x)) (hwf : sharedWF_f8 Pt ℓ w n q (fig8ToQ ℓ Pt g₀ x) r) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8AnsBack ℓ Pt g₀ x r) :=
  sharedWF_f8_imp_fig8ChalAnsA g₀ hcap x r hwf

theorem f8Default_chalAns_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {capTag : SMTag → ℕ} (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : SMTag)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) :=
  f8Default_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem f8_gsuppFiniteAll_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (capTag : SMTag → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      (fig8ChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .dl) (max (capTag .ij) (capTag .cr)))))
  intro α oa
  exact f8_gsuppFiniteAll_of_wire_cr (A := fig8ChalAnsA_at w capPrim capTag capNat) (capMax := capMax) hLawfulPt f
    (fun g x y hy => by
      rcases g with o | (s | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by dsimp only [capMax]; omega))
    (fun x y s hy ha => hy.2.2.2 s ha) oa

/-- Native challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with per-tag `capTag` and
`bPost w` (`35` on `w ≤ 192`) on `.cr`. -/
@[expose] def f8ChalQC_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  let entry : (g₀ : SMTag) → Gen × ℕ × ℕ × (((fig8SmIface ℓ Pt).dom g₀).denote → ℕ)
    | .tr =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .tr))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .tr) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .tr) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .tr x) :
             (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .tr
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .tr) hnt) w Lx + 12)
    | .ch =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .ch))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .ch) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .ch) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .ch x) :
             (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .ch
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .ch) hnt) w Lx + 12)
    | .dl =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .dl))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .dl) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .dl) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .dl x) :
             (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .dl
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .dl) hnt) w Lx + 12)
    | .ij =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .ij))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .ij) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod .ij) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .ij x) :
             (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .ij
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod .ij) hnt) w Lx + 12)
    | .cr =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
        let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
        let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
        let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)
        (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk (capTag .cr))
           (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw)
           (compileExpr w E0 ePost) (5 + S0.len + 5) 5
           (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw),
         ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) + exprLen E0 ePost + 6,
         max 3 (exprReq E0 ePost + 2),
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
             (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .cr
           2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
             bPost w * ePost.cost + 6)
  { gQ := fun g₀ => (entry g₀).1
    lQ := fun g₀ => (entry g₀).2.1
    rQ := fun g₀ => (entry g₀).2.2.1
    XQ := fun g₀ => (entry g₀).2.2.2 }

/-- Flat-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def f8SessQueryCode_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeOfChal (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` (including `.spqrChainAddEpoch`)
with `capPrim` and `capTag` (`simFig8`). -/
@[expose] def f8SessQueryCodeAll_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeAll (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

private theorem fig8Tag_at_primOKC_ne_cr {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    {g₀ : SMTag} (hw0 : 0 < w) (hcap : Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) (hne : g₀ ≠ .cr) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fig8ChalAnsA_at w capPrim capTag capNat)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag g₀))
        (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod g₀) hnt + 12) 1
      (J_re.dom (.inr (.inr g₀))) (J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
        B * J_re.qCost (.inr (.inr g₀)) +
          (2 * (5 + S0.time x + 5) + Lx + 4 +
            ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w Lx + 12)) := by
  intro f J_re BR S0 hnt
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact PrimOKC.mono_time
    (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hcapNat hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
      (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀)) (fig8Cod_adm_ne_cr g₀ hne)
      (fun _ _ => by
        cases g₀ with
        | tr | ch | dl | ij => exact Iff.rfl
        | cr => exact absurd rfl hne)
      S0
      (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fig8SmAns_layEnc_ne_cr g₀ hne))
    (fun _ => Nat.le_add_left _ _)

theorem f8ChalQC_at_cr_primOKC {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (hA : ∀ x a, A (.inr (.inr .cr)) x a ↔
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr .cr)) x a)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let qc := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) A
      (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (J_re.dom (.inr (.inr .cr))) (J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) := by
  intro f J_re BR qc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
  let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
  let cap := capTag .cr
  let hcap := hcapTag
  let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
  have hlay : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a) :=
    fun _ a => fig8St_layEnc_toCrRaw a
  have hdec : ∀ x : (J_re.dom (.inr (.inr .cr))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr .cr) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr .cr) : J_re.Tag), x⟩ []
  have hlenEq : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) cap (.inr (.inr .cr)) x a ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
    intro x a
    change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a)).length ≤ cap ↔ _
    rw [hlay x a]
  refine PrimOKC.mono_time ?_ (fun _ => Nat.le_add_left _ _)
  exact queryPrimOKN_post_bPost (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) (A := A)
    (A₀ := sessWireAnsA (fig8SmWireBij ℓ Pt) cap)
    (rawT := fig8CrRawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧ Fits w bs.length ∧
      v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr .cr))
    (fun _ a => clampCrRaw capNat a) (fun _ a => clampCr capNat a) ePost (crPostExpr_exprExtra cap)
    (fun x a ha0 => crRaw_valFitsW_of_len hcap hcapNat ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_fitsW_of_len hw0 hcap ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_eval_of_len ((hlenEq x a).mp ha0)) (fun x a ha =>
      let ⟨ha0, _, hnl, hcr⟩ := (hA x a).mp ha
      ⟨ha0, clampCr_eq_self a hnl hcr⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact (hA x (clampCr capNat a)).mpr
        ⟨(hlenEq x (clampCr capNat a)).mpr (le_trans (toCrRaw_clampCr_length_le a) ha0'),
          valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcap hcapNat ha0'),
          natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)),
          ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap) (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk) (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length
      rw [← fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr x]
      exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk =>
      pqLenGuardBlk_sessWireAnsA_ok hw0 hcap fig8G_sigma_split (fig8SmWireBij ℓ Pt) M p o hblk)
    (fun p o hb hblk =>
      sLayPt_desFOKN_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
          (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a),
        ⟨toCrRaw a, hlay x a, by rw [hlay x a]; exact fits_mono ha0' hcap, rfl⟩,
        sessWire_pair_split fig8G_sigma_split (fig8SmWireBij ℓ Pt) (.inr (.inr .cr)) x a⟩)
    (fun x a ha0 => by
      let B := sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt)
      have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) fig8G_sigma_split (fig8SmWireBij ℓ Pt)
        (.inr (.inr .cr)) x a
      change (B.pairCodec.encode ⟨⟨.inr (.inr .cr), x⟩, a⟩).length ≤
        (BitCodec.encode (B.toQ (.inr (.inr .cr)) x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left ha0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

theorem f8ChalQC_at_ok {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_at w capPrim capTag capNat) (f8ChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec
    let _ := BR.pairCodec
    cases g₀ with
    | tr => exact fig8Tag_at_primOKC_ne_cr hw0 (hcapTag .tr) hcapNat hLawfulPt hPt M (by decide)
    | ch => exact fig8Tag_at_primOKC_ne_cr hw0 (hcapTag .ch) hcapNat hLawfulPt hPt M (by decide)
    | dl => exact fig8Tag_at_primOKC_ne_cr hw0 (hcapTag .dl) hcapNat hLawfulPt hPt M (by decide)
    | ij => exact fig8Tag_at_primOKC_ne_cr hw0 (hcapTag .ij) hcapNat hLawfulPt hPt M (by decide)
    | cr =>
        exact f8ChalQC_at_cr_primOKC (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (A := fig8ChalAnsA_at w capPrim capTag capNat)
          hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M

theorem f8SessQueryCode_at_okOn {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fig8ChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_at w hw0 capPrim capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcapPrim hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (fig8ChalAnsA_at_prim capTag) (f8ChalQC_at w hw0 capTag capNat) M
    (f8ChalQC_at_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

end Fig8PerTag

/-! ## §5. Per-Tag `Fig8DFG` Challenger Kit (`dfChalAnsA_at`, `dfChalQC_at`, `dfSessQueryCode_at`) -/

section Fig8DFPerTag

private theorem fig8SmDFAns_layEnc_ne_cr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ) (.inr (fig8DFToQ ℓ Pt g₀ x))
        (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
    rfl
  cases g₀ with
  | tr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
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
  | df =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | cr => exact absurd rfl hne

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` (`capPrim` on primitive tags,
`capTag g₀` on challenger tag `g₀`). -/
@[expose] def dfChalAnsA_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
  | .inl o, x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (capTag g₀) capNat (.inr (.inr g₀)) x y

theorem dfChalAnsA_at_prim {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_df_imp_dfChalAnsA_at {ℓ w n q capPrim : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {capTag : SMTagDF → ℕ}
    (g₀ : SMTagDF) (hcap : fig8DFAnsCap ℓ q n g₀ ≤ capTag g₀) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (r : (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g₀ x)) (hwf : sharedWF_df Pt ℓ w n q (fig8DFToQ ℓ Pt g₀ x) r) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8DFAnsBack ℓ Pt g₀ x r) :=
  sharedWF_df_imp_fig8DFChalAnsA g₀ hcap x r hwf

theorem dfDefault_chalAns_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {capTag : SMTagDF → ℕ} (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : SMTagDF)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x default) :=
  dfDefault_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem df_gsuppFiniteAll_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (capTag : SMTagDF → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f)
      (dfChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .dl) (max (capTag .ij) (max (capTag .df) (capTag .cr))))))
  intro α oa
  exact df_gsuppFiniteAll_of_wire_cr (A := dfChalAnsA_at w capPrim capTag capNat) (capMax := capMax) hLawfulPt f
    (fun g x y hy => by
      rcases g with o | (s | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by dsimp only [capMax]; omega))
    (fun x y s hy ha => hy.2.2.2 s ha) oa

/-- Native challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) with per-tag `capTag` and
`bPost w` (`35` on `w ≤ 192`) on `.cr`. -/
@[expose] def dfChalQC_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let entry : (g₀ : SMTagDF) → Gen × ℕ × ℕ × (((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ)
    | .tr =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .tr))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .tr) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .tr) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .tr x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .tr
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .tr) hnt) w Lx + 12)
    | .ch =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .ch))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .ch) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .ch) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ch x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ch
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ch) hnt) w Lx + 12)
    | .dl =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .dl))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .dl) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .dl) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .dl x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .dl
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .dl) hnt) w Lx + 12)
    | .ij =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .ij))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .ij) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .ij) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ij x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ij
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ij) hnt) w Lx + 12)
    | .df =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .df
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .df (by decide))
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag .df))
           (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .df) hnt) (5 + S0.len + 5) 5,
         (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod .df) hnt + 12,
         1,
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .df x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .df
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .df) hnt) w Lx + 12)
    | .cr =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
        let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
        let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
        let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)
        (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk (capTag .cr))
           (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw)
           (compileExpr w E0 ePost) (5 + S0.len + 5) 5
           (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw),
         ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) + exprLen E0 ePost + 6,
         max 3 (exprReq E0 ePost + 2),
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .cr
           2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
             bPost w * ePost.cost + 6)
  { gQ := fun g₀ => (entry g₀).1
    lQ := fun g₀ => (entry g₀).2.1
    rQ := fun g₀ => (entry g₀).2.2.1
    XQ := fun g₀ => (entry g₀).2.2.2 }

/-- Flat-tag `QueryCode` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` with `capPrim` and `capTag`
(`challSimDF`). -/
@[expose] def dfSessQueryCode_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal (fig8SmDFWireBij ℓ Pt) w hw0 capPrim (dfChalQC_at w hw0 capTag capNat)

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` (including `.spqrChainAddEpoch`)
with `capPrim` and `capTag` (`simDeliverForge`). -/
@[expose] def dfSessQueryCodeAll_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll (fig8SmDFWireBij ℓ Pt) w hw0 capPrim (dfChalQC_at w hw0 capTag capNat)

private theorem fig8DFTag_at_primOKC_ne_cr {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTagDF → ℕ}
    {g₀ : SMTagDF} (hw0 : 0 < w) (hcap : Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) (hne : g₀ ≠ .cr) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (dfChalAnsA_at w capPrim capTag capNat)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag g₀))
        (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt + 12) 1
      (J_re.dom (.inr (.inr g₀))) (J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag g₀
        B * J_re.qCost (.inr (.inr g₀)) +
          (2 * (5 + S0.time x + 5) + Lx + 4 +
            ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt) w Lx + 12)) := by
  intro f J_re BR S0 hnt
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  exact PrimOKC.mono_time
    (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hcapNat hPt hL fig8DFG_sigma_split
      (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
      (fig8DFCod_adm_ne_cr g₀ hne)
      (fun _ _ => by
        cases g₀ with
        | tr | ch | dl | ij | df => exact Iff.rfl
        | cr => exact absurd rfl hne)
      S0
      (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fig8SmDFAns_layEnc_ne_cr g₀ hne))
    (fun _ => Nat.le_add_left _ _)

theorem dfChalQC_at_cr_primOKC {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    (hA : ∀ x a, A (.inr (.inr .cr)) x a ↔
      dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr .cr)) x a)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let qc := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) A
      (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (J_re.dom (.inr (.inr .cr))) (J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) := by
  intro f J_re BR qc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
  let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
  let cap := capTag .cr
  let hcap := hcapTag
  let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
  have hlay : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
          (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a) :=
    fun _ a => fig8St_layEnc_toCrRaw a
  have hdec : ∀ x : (J_re.dom (.inr (.inr .cr))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr .cr) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr .cr) : J_re.Tag), x⟩ []
  have hlenEq : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) cap (.inr (.inr .cr)) x a ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
    intro x a
    change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
        (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a)).length ≤ cap ↔ _
    rw [hlay x a]
  refine PrimOKC.mono_time ?_ (fun _ => Nat.le_add_left _ _)
  exact queryPrimOKN_post_bPost (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) (A := A)
    (A₀ := sessWireAnsA (fig8SmDFWireBij ℓ Pt) cap)
    (rawT := fig8CrRawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧ Fits w bs.length ∧
      v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr .cr))
    (fun _ a => clampCrRaw capNat a) (fun _ a => clampCr capNat a) ePost (crPostExpr_exprExtra cap)
    (fun x a ha0 => crRaw_valFitsW_of_len hcap hcapNat ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_fitsW_of_len hw0 hcap ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_eval_of_len ((hlenEq x a).mp ha0)) (fun x a ha =>
      let ⟨ha0, _, hnl, hcr⟩ := (hA x a).mp ha
      ⟨ha0, clampCr_eq_self a hnl hcr⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact (hA x (clampCr capNat a)).mpr
        ⟨(hlenEq x (clampCr capNat a)).mpr (le_trans (toCrRaw_clampCr_length_le a) ha0'),
          valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcap hcapNat ha0'),
          natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)),
          ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap) (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk) (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length
      rw [← fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr x]
      exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk =>
      pqLenGuardBlk_sessWireAnsA_ok hw0 hcap fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) M p o
        hblk)
    (fun p o hb hblk =>
      sLayPt_desFOKN_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
          (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a),
        ⟨toCrRaw a, hlay x a, by rw [hlay x a]; exact fits_mono ha0' hcap, rfl⟩,
        sessWire_pair_split fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (.inr (.inr .cr)) x a⟩)
    (fun x a ha0 => by
      let B := sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt)
      have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (.inr (.inr .cr)) x a
      change (B.pairCodec.encode ⟨⟨.inr (.inr .cr), x⟩, a⟩).length ≤
        (BitCodec.encode (B.toQ (.inr (.inr .cr)) x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left ha0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

theorem dfChalQC_at_ok {ℓ w capPrim capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_at w capPrim capTag capNat) (dfChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec
    let _ := BR.pairCodec
    cases g₀ with
    | tr => exact fig8DFTag_at_primOKC_ne_cr hw0 (hcapTag .tr) hcapNat hLawfulPt hPt M (by decide)
    | ch => exact fig8DFTag_at_primOKC_ne_cr hw0 (hcapTag .ch) hcapNat hLawfulPt hPt M (by decide)
    | dl => exact fig8DFTag_at_primOKC_ne_cr hw0 (hcapTag .dl) hcapNat hLawfulPt hPt M (by decide)
    | ij => exact fig8DFTag_at_primOKC_ne_cr hw0 (hcapTag .ij) hcapNat hLawfulPt hPt M (by decide)
    | df => exact fig8DFTag_at_primOKC_ne_cr hw0 (hcapTag .df) hcapNat hLawfulPt hPt M (by decide)
    | cr =>
        exact dfChalQC_at_cr_primOKC (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (A := dfChalAnsA_at w capPrim capTag capNat)
          hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M

theorem crPostExpr_exprReq_le {ℓ cap : ℕ} {Pt : Type} :
    exprReq (loopBase (emptyOps (atomicSig ℓ Pt))) (crPostExpr (ℓ := ℓ) (Pt := Pt) cap) ≤ 28 := by
  simp only [crPostExpr, exprReq, loopBase, Computational.Proofs.WordRAM.Compile.Templates.ListMap.foldrBReq]
  omega

theorem f8ChalQC_at_rQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : SMTag → ℕ) (g₀ : SMTag) :
    (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ ≤ 30 := by
  cases g₀ with
  | tr | ch | dl | ij => change 1 ≤ 30; omega
  | cr =>
      have h := crPostExpr_exprReq_le (ℓ := ℓ) (Pt := Pt) (cap := capTag .cr)
      change max 3 (exprReq (loopBase (emptyOps (atomicSig ℓ Pt)))
        (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)) + 2) ≤ 30
      omega

theorem dfChalQC_at_rQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) :
    (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ ≤ 30 := by
  cases g₀ with
  | tr | ch | dl | ij | df => change 1 ≤ 30; omega
  | cr =>
      have h := crPostExpr_exprReq_le (ℓ := ℓ) (Pt := Pt) (cap := capTag .cr)
      change max 3 (exprReq (loopBase (emptyOps (atomicSig ℓ Pt)))
        (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)) + 2) ≤ 30
      omega

end Fig8DFPerTag

end Computational.Proofs.WordRAM.Session.OuterDFChalAt
