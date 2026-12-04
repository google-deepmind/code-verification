/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import GenCanonC and QueryCodeCanonOn appear in exported canon combinator signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import primCallWords appears in exported theorem signature
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv2Spec and SessCoin2Spec appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds and dynFsCompileCodeInst appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum -- proof-setup: allow-public-import CompXBSum and iterSum appear in exported canon combinator signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizePhase
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.BankedSessionCanonBase
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic Banked Session Phase Specs for Slice `s2` Two-Stage `Fs` Reductions (`BankedSessionSpecsS2TwoStage`)

**Not trusted.** Provides the two-stage `D.fs` (`prgRedZero`, `prgRedAuth`, `multiRed`,
`multiRedAuth`) adapters for `#22` (`BankedSessionSpecs.SessionRedsPhaseSpecs`) on the
`(idA, idB)`-independent compiled `FsRAMReds` bundle `dynFsCompiledReds`:

* `§1` Unconditional `QueryCodeCanonOn` bridges (`s2TwoStage_fsCoinQC_canonOn`,
  `s2TwoStage_slotOtccaQC_canonOn`) for `fsCoinQC` and `slotOtccaQC`.
* `§2` Unconditional step-indexed `Comp.iter` canon combinator (`s2TwoStage_genCanon_iter_sum`) and
  `CompXBSum` canon compiler (`s2TwoStage_compileComp_fsEMF_canonSum`).
* `§3` Unconditional `ramProgramBits ≤ 2 ^ 41` (`≤ 2 ^ 55`), program-length `≤ 2 ^ 40` (`≤ 2 ^ 42`),
  and `advQuerySitesAux < 2 ^ 64` code/site caps across all 4 dynamic two-stage `Fs` transducers.
* `§4` Unconditional `sessAllPrimCap ≤ fsPrimAnsCap`, `primCallWords`, and `bankSz` headroom bridges,
  plus explicit open phase-execution hypothesis bundles (`s2TwoStage_CoinPhaseHyps`,
  `s2TwoStage_AdvPhaseHyps`).
* `§5` `SessCoin2Spec` & `SessAdv2Spec` adapters (`s2TwoStage_prgRedZero`, `s2TwoStage_prgRedAuth`,
  `s2TwoStage_multiRed`, `s2TwoStage_multiRedAuth`, plus `*_at` and `*_fsCap` variants) and
  Regime A & B kernel-checked witnesses (unbounded query length `n_red = 2 ^ 130` in Regime B).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ sessionRAMTimeMax)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt packBits)
open ReductionDsl (B Comp Env Expr Iface Ops PlainT Sig TwoStageCostedReduction Ty U64
  atomicFsOps atomicSig iterM slotOtccaTargetIface)
open SessionPrim (instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (padPrimBij primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open Computational.Proofs.WordRAM.Compile.CanonLoops (ClosedInstr concreteLoopCanonOK
  runCanonWhere_of_closed)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC GenCanonCF PrimCanonC
  QueryCodeCanonOn RunCanonWhere WireQDom exists_mem_support_of_jSpec_map exprGenOKF_of_genOK
  genCanon_bind genCanon_caseOpt genCanon_caseSum genCanon_ite genCanon_queryAt genCanon_ret
  genCanon_sample runCanonWhere_branch runCanonWhere_det_seq runCanonWhere_jump
  runCanonWhere_sub_spec wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter fits_iter iterDec iterDec_length
  iterInit iterInit_length wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_OK atomicSignalMsgParseTbl_covers_signalMsgParse)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Slots gsupp numRegs regFp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length r2 r3)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_primAdd_domain
  lawful_sessPrimDomain lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageQBufOK stageQBufOKWhere)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN nwSerCode nwSerCode_length nwSer_serFOK
  serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (addOracleSigma_encode_split adm_noTbl
  sessCodIn sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr
  singleOracleSigma_encode_split slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag lawful_wireBij_domCodec
  ptEncDomSer regQ_ge13 sEnc_eq_aEnc sessDomSer_bits_add sessDomSer_bits_coin slotOtccaChalSer
  slotOtccaChalSer_bits_inr symOpDomSer tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonBase (primCanonC_mono_time
  qfree_pqLenGuardBlk queryPrimCanonClamp_cap)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCovPrimCode fsPrimAnsCap
  fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_okOn fsEMF
  fsOpB fsPureMFTbl_extOKOn fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompOKG_iter_sum CompXBSum IterInvSum iterSum
  iter_bodyPre_sum iter_init_sum iter_step_sum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinBijR fsCoinPadIfaceR slotOtccaTargetIfaceR
  slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR coinWireAnsA
  flatDesConst fsCoinPadA fsSlotPadA padDomCodec padPairCodec padWireAnsA sLayPt_desFOKN_flat
  slotG_sigma_split slotOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotOtccaWireBij)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)

open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on slotOtccaQC_canonOn)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage

/-! ## §1. `QueryCodeCanonOn` for `fsCoinQC` and `slotOtccaQC` -/

/-- Canonical query-buffer predicate for `SessCoin2Spec` (`sessPrimSpec ℓ Pt`). -/
@[expose] def s2TwoStage_coinQBufOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    ℕ → List Bool → Prop :=
  fun rawLen qbs =>
    ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length

/-- Query-domain predicate on `fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR …)`
bounding outgoing `SlotG` query bit-lengths by `n_out` and enforcing `qPredOut` (`True` on
primitive calls). -/
@[expose] def s2TwoStage_slotQDom (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n_out : ℕ)
    (qPredOut : (SlotG Pt ℓ).Domain → Prop) :
    ∀ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote →
        Prop
  | .inl (.inr (.inr g₀)), x =>
      let gq := (slotOtccaWireBij ℓ Pt).toQ g₀ x
      (BitCodec.encode gq).length ≤ n_out ∧ qPredOut gq
  | _, _ => True


private theorem pqLenGuardBlk_coin_ok_local {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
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

private theorem fsCovPrimCode_canon_coin {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hPtL : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true }) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q → Prop),
      PrimCanonC (O := atomicFsOps ℓ Pt C encT) P (fun _ _ => True)
        (s2TwoStage_coinQBufOK ℓ Pt) w (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        (fsCovPrimCode ℓ Pt w hw0 n [] o).1 (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
        (fun _ => Comp.query (I := I_coin) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * I_coin.qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) := by
  intro _ _ I_coin P
  let B := fsCoinBijR ℓ Pt C encT w hw0
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt).Domain := lawful_sessPrimDomain ℓ Pt hPtL
  rcases o with ⟨op, ho⟩
  rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
      ⟨.inr (.inl .ptEncPk), ho⟩
    let gTag : I_coin.Tag := .inl (.inl o')
    let cap := fsPrimAnsCap ℓ n .ptEnc
    let tCod := sessCodTy ℓ Pt .ptEnc
    let hnt := adm_noTbl tCod rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := rfl
    have hfc : flatDesConst tCod ≤ 1024 := Nat.le_of_ble_eq_true rfl
    have hbits : ∀ x, (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x =
        BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : I_coin.Tag, (I_coin.dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : I_coin.Tag, (I_coin.dom g).denote)) =
        some (⟨gTag, x⟩, []) :=
      fun x => by simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    have hraw := (queryPrimCanonClamp_cap
      (O := atomicFsOps ℓ Pt C encT) (I := I_coin) (enc := aEnc ℓ Pt)
      (A := fsCoinPadA ℓ Pt C encT w hw0 n)
      (A₀ := coinWireAnsA hw0 cap) (A_g := coinWireAnsA hw0 cap)
      (clampTag := fun _ _ a => a)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x) ∧
        n0 = ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16) (capAns := fun _ => cap)
      (L := fun x => ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x).length + cap)
      hw0 gTag (fun _ a => a) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (fun _ _ ha => ⟨ha, rfl⟩) (fun _ _ ha => ha)
      (nwSerCode_length (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) regX)
      (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      (fun o1 => qfree_pqLenGuardBlk cap o1) (by decide)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        nwSer_serFOK hw0 regQ_ge13 (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
          RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_coin_ok_local hw0 (hcap .ptEnc) RAMMacros.none p o1 hblk)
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
          ⟨hlay.symm, hy⟩, hy, rfl⟩)
      (fun x y hy => by
        change (BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
          ((ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x).length + cap
        rw [List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).2 P (fun _ _ => True)
        (s2TwoStage_coinQBufOK ℓ Pt) (fun x _ => ⟨B.toQ gTag x, rfl, rfl⟩)
    exact primCanonC_mono_time hraw (fun x => by dsimp only [fsCovPrimCode, ptEncDomSer, cap]; omega)
  · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
      ⟨.inr (.inr symOp), ho⟩
    let gTag : I_coin.Tag := .inl (.inl o')
    let cap := fsPrimAnsCap ℓ n (.sym symOp)
    let tCod := sessCodTy ℓ Pt (.sym symOp)
    have hadm : adm ℓ Pt tCod = true := by cases symOp <;> rfl
    have hfl : tyFlat tCod = true := by cases symOp <;> rfl
    let hnt := adm_noTbl tCod hadm
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases symOp <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by cases symOp <;> exact Nat.le_of_ble_eq_true rfl
    have hbits : ∀ x, (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x =
        BitCodec.encode (B.toQ gTag x) :=
      fun x => sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl x
    have hdec : ∀ x, BitCodec.decode
        (α := Σ g : I_coin.Tag, (I_coin.dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : I_coin.Tag, (I_coin.dom g).denote)) =
        some (⟨gTag, x⟩, []) :=
      fun x => by simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    have hAg : ∀ x y, fsCoinPadA ℓ Pt C encT w hw0 n gTag x y ↔
        coinWireAnsA hw0 cap gTag x y :=
      fun _ _ => by cases symOp <;> exact Iff.rfl
    have hraw := (queryPrimCanonClamp_cap
      (O := atomicFsOps ℓ Pt C encT) (I := I_coin) (enc := aEnc ℓ Pt)
      (A := fsCoinPadA ℓ Pt C encT w hw0 n)
      (A₀ := coinWireAnsA hw0 cap) (A_g := coinWireAnsA hw0 cap)
      (clampTag := fun _ _ a => a)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x =>
        ws = packBits w ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x) ∧
        n0 = ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16) (capAns := fun _ => cap)
      (L := fun x => ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp).bits x).length + cap)
      hw0 gTag (fun _ a => a) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (fun x a ha => ⟨(hAg x a).mp ha, rfl⟩) (fun x a ha => (hAg x a).mpr ha)
      (nwSerCode_length (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp) regX)
      (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      (fun o1 => qfree_pqLenGuardBlk cap o1) (by decide)
      serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk =>
        nwSer_serFOK hw0 regQ_ge13 (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] symOp)
          RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec
      (fun p o1 hblk => pqLenGuardBlk_coin_ok_local hw0 (hcap (.sym symOp)) RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi))
          (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ =>
            ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcap (.sym symOp)) (hbs ▸ hle)),
              by omega⟩)
          hblk)
      (fun _ y hy => by
        have hlay : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y =
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) :=
          (sLayPt_layEnc_eq_sLay tCod hnt y).trans (sessCodLay_layEnc (.sym symOp) y)
        refine ⟨(instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y),
          ⟨hlay.symm, hy⟩, hy, ?_⟩
        cases symOp <;> rfl)
      (fun x y hy => by
        have hsp : BitCodec.encode
            (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_coin.Tag, (I_coin.dom g).denote),
              (wireSpec I_coin).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
          cases symOp <;> rfl
        rw [hsp, List.length_append, ← hbits x]
        exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).2 P (fun _ _ => True)
        (s2TwoStage_coinQBufOK ℓ Pt) (fun x _ => ⟨B.toQ gTag x, rfl, rfl⟩)
    exact primCanonC_mono_time hraw (fun x => by dsimp only [fsCovPrimCode, symOpDomSer, cap]; omega)

/-- **`QueryCodeCanonOn` for `fsCoinQC`** on `( ·.isLeft = true )`. -/
theorem s2TwoStage_fsCoinQC_canonOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q → Prop),
      QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P (fun _ _ => True)
        (s2TwoStage_coinQBufOK ℓ Pt) w (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n) 35
        (fun g => g.isLeft = true) (fsCoinQC ℓ Pt C encT w hw0 n) := by
  intro _ _ I_coin P
  rintro ((o | ⟨_, hs⟩ | g₀) | r) hU
  · exact fsCovPrimCode_canon_coin hw0 hw192 hPtL hPt hcapP o P
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU


private theorem sum_domain_encode_inl {ι₁ ι₂ : Type} (S₁ : OracleSpec ι₁) (S₂ : OracleSpec ι₂)
    [BitCodec S₁.Domain] [BitCodec S₂.Domain] (p : S₁.Domain) :
    BitCodec.encode (.inl p : (S₁ + S₂).Domain) = false :: BitCodec.encode p := rfl

private theorem sum_domain_encode_inr {ι₁ ι₂ : Type} (S₁ : OracleSpec ι₁) (S₂ : OracleSpec ι₂)
    [BitCodec S₁.Domain] [BitCodec S₂.Domain] (q : S₂.Domain) :
    BitCodec.encode (.inr q : (S₁ + S₂).Domain) = true :: BitCodec.encode q := rfl

private theorem padDom_encode_eq {ℓ : ℕ} {Pt ιW : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W J)
    (g : (fsPadIface ℓ Pt C encT W J).Tag)
    (x : ((fsPadIface ℓ Pt C encT W J).dom g).denote) :
    let _ := padDomCodec ℓ Pt C encT W J hI
    BitCodec.encode (⟨g, x⟩ : (wireSpec (fsPadIface ℓ Pt C encT W J)).Domain) =
      BitCodec.encode ((fsPadSurj ℓ Pt C encT W J hI).toQ g x) := rfl

/-- `s2TwoStage_slotQDom` implies `stageQBufOKWhere` on every `.isLeft = true` tag of `I_slot`. -/
theorem s2TwoStage_slotQDom_qBufOK {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (qPredOut : (SlotG Pt ℓ).Domain → Prop) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ g x, g.isLeft = true → s2TwoStage_slotQDom ℓ Pt C encT w hw0 n_out qPredOut g x →
      stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) n_out qPredOut
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I_slot).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I_slot).Domain)) := by
  intro hI _ I_slot g x hU hQ
  let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · rcases hto : B.toQ (.inl (.inl o)) x with pq | gq
    · have hbs :
          BitCodec.encode (⟨.inl (.inl o), x⟩ : (wireSpec I_slot).Domain) =
          false :: BitCodec.encode pq :=
        (padDom_encode_eq hI _ x).trans
          ((congrArg BitCodec.encode hto).trans
            (sum_domain_encode_inl (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) pq))
      rw [hbs]
      exact ⟨pq, rfl⟩
    · rcases o with ⟨_ | (ptOp | symOp), ho⟩
      · exact nomatch ho
      · cases ptOp; cases hto
      · cases symOp <;> cases hto
  · exact nomatch hs
  · have hto : B.toQ (.inl (.inr (.inr g₀))) x = .inr ((slotOtccaWireBij ℓ Pt).toQ g₀ x) := rfl
    have hbs :
        BitCodec.encode (⟨.inl (.inr (.inr g₀)), x⟩ : (wireSpec I_slot).Domain) =
        true :: BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ g₀ x) :=
      (padDom_encode_eq hI _ x).trans
        ((congrArg BitCodec.encode hto).trans
          (sum_domain_encode_inr (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) _))
    rw [hbs]
    exact ⟨Nat.succ_le_succ hQ.1, (slotOtccaWireBij ℓ Pt).toQ g₀ x, hQ.2, rfl⟩
  · exact Bool.noConfusion hU


private theorem fsPure_extOK35 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) :
    ExtOKOn (fun o => fsPureOpB o = true) w RAMMacros.none (aEnc ℓ Pt) 35
      (inlineE ((Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w).orElse
        (atomicSignalMsgParseTbl ℓ Pt w))) := by
  rw [← sEnc_eq_aEnc]
  exact fsPureMFTbl_extOKOn ℓ Pt w 35 hw (by omega) RAMMacros.none
    (atomicSignalMsgParseTbl ℓ Pt w)
    (atomicSignalMsgParseTbl_OK ℓ Pt w 35 hw)
    (atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w)

/-- **`QueryCodeCanonOn` for `slotOtccaQC`** (delegating to `BankedSessionSpecsS2Adv1Canon.slotOtccaQC_canonOn`). -/
theorem s2TwoStage_slotOtccaQC_canonOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q → Prop)
      (Q : ∀ g : I_slot.Tag, (I_slot.dom g).denote → Prop)
      (qBufOK : ℕ → List Bool → Prop),
      (∀ g x, g.isLeft = true → Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I_slot).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec I_slot).Domain))) →
      QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt)
        (fsSlotPadA ℓ Pt C encT w hw0 n) 35
        (fun g => g.isLeft = true) (slotOtccaQC ℓ Pt C encT w hw0 n) :=
  slotOtccaQC_canonOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS

/-- **`compileComp` canon (`GenCanonC`) for `fsEMF` + `asmExtCodeC` from `CompXBSum`**
(delegating to `BankedSessionSpecsS2Adv1Canon.asmCompileComp_canonSum_on`). -/
theorem s2TwoStage_compileComp_fsEMF_canonSum {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {A : AnsPred I} {Uq : I.Tag → Prop}
    (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (sc : SampCode I) (qc : QueryCode I)
    (hsc : SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc)
    (hqc : QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt) A 35 Uq qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hOc : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm)
    (hUc : QueriesIn Uq cm) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    GenCanonC P Q qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) X cm :=
  asmCompileComp_canonSum_on (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) sc qc
    (fun e he => compileExpr_sumInl_okOn (M := RAMMacros.none) (enc := aEnc ℓ Pt) _
      (fsPure_extOK35 (ℓ := ℓ) (Pt := Pt) hw) (by omega) (by omega) e he)
    hsc hqc le_rfl hX hOc hUc

/-! ## §4. Answer/Word-Budget Bridges & Two-Stage Phase-Execution Hypothesis Bundles -/

section PhaseSpecs

open CryptoVerification.E2E (fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.RAM (advWire2 gameOf)
open _root_.MainSecurity (RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMWidthOK
  TwoStageRAMTransducer ansBudgetSum ramProgramBits restrictAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (primCallWords_le_div)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere SessAdv2Spec
  SessCoin2Spec sessAllPrimCap sessAllPrimCap_ge_1024 sessPhaseTimeMulti sessPhaseTimePrg2
  sessPubAnsCap sessPubQPred sessQueryMaxPub sessQueryMaxSlot sessSlotAnsCap sessSlotQPred
  shortAnsNonemptyAt_sessAllPrimCap shortAnsNonemptyAt_sessPrim_of_ge_1024)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (sessionBankSize
  sessionRAMTimeMax_four_mul_lt_bankSize)

/-- Unconditional domination `sessAllPrimCap ℓ o ≤ fsPrimAnsCap ℓ n_red o` on every `fsCov`-covered
primitive operation (`.ptEnc` and `.sym _`), eliminating any `bPrim ≤ fsPrimAnsCap` assumption at the
default `bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap (ℓ n_red : ℕ) (o : SessOp)
    (ho : fsCov o = true) :
    sessAllPrimCap ℓ o ≤ fsPrimAnsCap ℓ n_red o := by
  rcases o with symOp | _ | _ | _ | _ | _ | _
  · cases symOp <;> dsimp only [sessAllPrimCap, fsPrimAnsCap] <;> omega
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion ho
  · dsimp only [sessAllPrimCap, fsPrimAnsCap]; omega
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion ho

/-- Any `.inl pq` primitive call with `|encode pq| ≤ 14000` and `bPrim pq ≤ 4096` (`= fsPrimAnsCap`
on fixed-width symmetric/key ops) uses `≤ 505 ≤ 512` words at `64 ≤ w`, incurring `0` excess words
above `bPrimWords = 512`. -/
theorem s2TwoStage_primCallWords_sub_512_eq_zero {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] {w : ℕ} (hw64 : 64 ≤ w) {bPrim : Prim.Domain → ℕ} {pq : Prim.Domain}
    (hQ : (BitCodec.encode pq).length ≤ 14000) (hA : bPrim pq ≤ 4096) :
    primCallWords w bPrim pq - 512 = 0 := by
  have hle := primCallWords_le_div hw64 bPrim pq
  omega

/-- Unconditional `> 4×` bank-address headroom below `bankSz w = 2 ^ (w - 4)` from `RAMWordWindow w`
and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red`. -/
theorem s2TwoStage_bank_headroom {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    4 * (2 * sessionRAMTimeMax ℓ qep q n_red + n_red + 2) < bankSz w := by
  change 4 * (2 * sessionRAMTimeMax ℓ qep q n_red + n_red + 2) < sessionBankSize w
  exact sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW

/-- Open phase-execution hypothesis bundle (`hPhases`) for a 2-stage coin-target `Fs` transducer `R`
(`prgRedZero m` / `prgRedAuth m`); static register, program-bit (`≤ 2 ^ 41 ≤ 2 ^ 55`), program-length
(`≤ 2 ^ 40 ≤ 2 ^ 42`), and site-count (`< 2 ^ 64`) obligations are discharged unconditionally by
`§3`. -/
@[expose] def s2TwoStage_CoinPhaseHyps (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w n_red qep q : ℕ) (R : TwoStageRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  let G_in := FsPubG Pt ℓ
  let ansG_in := sessPubAnsCap ℓ q
  let n_in := sessQueryMaxPub ℓ n_red
  let In := (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)
  let qF := fsQ q
  let c_map := fsRatchetCostBudgetN (fsQ q) (qep + 1)
  let tBudget := sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red
  let qPredIn := sessPubQPred ℓ n_red
  ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
    (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    (InvPre : In → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : In → ℕ → RAMSnapshot R.r → Prop)
    (InvFin : In → RAMSnapshot R.r → Prop),
    tInit ≤ R.tInit ∧
    (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq) ∧
    tRes ≤ R.tRes ∧
    (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq) ∧
    tCD ≤ R.tCD ∧
    tFin ≤ R.tFin ∧
    tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤ tBudget ∧
    Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
    Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
    Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
    Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
    (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.initP tInit Q_init.qPrim
        (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => InvPre x qF snap₀)
        (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
        (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
          qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.initP tInit bPrim (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
        R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
      (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r),
        InvPre x (fuel₁' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handlePreP tPre Q_pre.qPrim
            (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              match outBits with
              | true :: _ =>
                  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.resumeP tRes Q_res.qPrim
                    (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
                    (fun respBits snap₁ =>
                      respBits.length ≤ ansG_in gq ∧
                      BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                        BitCodec.encode gq ++ respBits ∧
                      InvPost x qF snap₁)
                    snap' [] ∧
                  RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
                    (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                      qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
                    R.resumeP tRes bPrim snap' [] ∧
                  CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
                    R.resumeP tRes Q_res snap' []
              | false :: respBits =>
                  respBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ++ respBits ∧
                  InvPre x fuel₁' snap'
              | [] =>
                  ([] : List Bool).length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf G_in).decR gq []⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ∧
                  InvPre x fuel₁' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
            (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
              qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
            R.handlePreP tPre bPrim snap (BitCodec.encode gq) ∧
          CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
            R.handlePreP tPre Q_pre snap (BitCodec.encode gq)) ∧
      (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r),
        InvPost x (fuel₂' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handlePostP tPost Q_post.qPrim
            (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ outBits ∧
              InvPost x fuel₂' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
            (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
              qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
            R.handlePostP tPost bPrim snap (BitCodec.encode gq) ∧
          CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
            R.handlePostP tPost Q_post snap (BitCodec.encode gq)) ∧
      (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
        InvPre x fuel₁ snap →
        ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.chDoneP tCD Q_cd.qPrim
            (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ snap' => InvFin x snap') snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
            (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
              qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
            R.chDoneP tCD bPrim snap [b] ∧
          CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
            R.chDoneP tCD Q_cd snap [b]) ∧
      (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
      (∀ (snap : RAMSnapshot R.r),
        InvFin x snap →
        ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.finishP tFin Q_fin.qPrim
            (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
            (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
              qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
            R.finishP tFin bPrim snap [b] ∧
          CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
            R.finishP tFin Q_fin snap [b]))

/-- Open phase-execution and semantic query-cap hypothesis bundle (`hQOutSem ∧ hPhases`) for a
2-stage `SlotG`-target `Fs` transducer `R` (`multiRed la` / `multiRedAuth la`); static register,
program-bit (`≤ 2 ^ 41 ≤ 2 ^ 55`), program-length (`≤ 2 ^ 40 ≤ 2 ^ 42`), and site-count (`< 2 ^ 64`)
obligations are discharged unconditionally by `§3`. -/
@[expose] def s2TwoStage_AdvPhaseHyps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (w n_red qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : TwoStageRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  let G_in := FsPubG Pt ℓ
  let G_out := SlotG Pt ℓ
  let ansG_in := sessPubAnsCap ℓ q
  let n_in := sessQueryMaxPub ℓ n_red
  let n_out := sessQueryMaxSlot ℓ n_red
  let In := (IdentityKey × IdentityKey) × Unit
  let qF := fsQ q
  let qOut := fsQ q
  let c_map := fsRatchetCostBudgetN (fsQ q) (qep + 1)
  let tBudget := sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red
  let qPredIn := sessPubQPred ℓ n_red
  let qPredOut := sessSlotQPred ℓ n_red
  ((∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP (A ()) (fun q' => q'.isRight = true) qF →
      AllGameQueriesWhere n_in qPredIn (A ()) →
      ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
        let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := G_out) ansSlot)
            (simulateQ (simPrimAdv primImpl G_out)
              (R.eval1Kernel w RAMMacros.none ws A x qF >>=
                fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
          (fun q' => q'.isRight = true) qOut) ∧
  (∃ (tInit tPre tRes tPost tCD tFin : ℕ)
    (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    (InvPre : In → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : In → ℕ → RAMSnapshot R.r → Prop)
    (InvFin : In → RAMSnapshot R.r → Prop),
    tInit ≤ R.tInit ∧
    (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq) ∧
    tRes ≤ R.tRes ∧
    (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq) ∧
    tCD ≤ R.tCD ∧
    tFin ≤ R.tFin ∧
    tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget ∧
    Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
    Q_init.qGame ≤ 4 ∧ Q_pre.qGame ≤ 2 ∧ Q_res.qGame ≤ 2 ∧
    Q_post.qGame ≤ 2 ∧ Q_cd.qGame ≤ 4 ∧ Q_fin.qGame ≤ 4 ∧
    Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
    Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
    Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
    (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.initP tInit Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim ansSlot)
        (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => InvPre x qF snap₀)
        (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.initP tInit
        (ansBudgetSum bPrim ansSlot)
        (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansSlot
        R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
      (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r),
        InvPre x (fuel₁' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePreP tPre Q_pre.qTotal
            (bankSz w) (ansBudgetSum bPrim ansSlot)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              match outBits with
              | true :: _ =>
                  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.resumeP tRes Q_res.qTotal
                    (bankSz w) (ansBudgetSum bPrim ansSlot)
                    (fun s => ∀ a ∈ s, a < bankSz w)
                    (fun respBits snap₁ =>
                      respBits.length ≤ ansG_in gq ∧
                      BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                        BitCodec.encode gq ++ respBits ∧
                      InvPost x qF snap₁)
                    snap' [] ∧
                  RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
                    (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.resumeP tRes
                    (ansBudgetSum bPrim ansSlot) snap' [] ∧
                  StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansSlot
                    R.resumeP tRes Q_res snap' []
              | false :: respBits =>
                  respBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ++ respBits ∧
                  InvPre x fuel₁' snap'
              | [] =>
                  ([] : List Bool).length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf G_in).decR gq []⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ∧
                  InvPre x fuel₁' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.handlePreP tPre
            (ansBudgetSum bPrim ansSlot) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansSlot
            R.handlePreP tPre Q_pre snap (BitCodec.encode gq)) ∧
      (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r),
        InvPost x (fuel₂' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePostP tPost Q_post.qTotal
            (bankSz w) (ansBudgetSum bPrim ansSlot)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ outBits ∧
              InvPost x fuel₂' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.handlePostP tPost
            (ansBudgetSum bPrim ansSlot) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansSlot
            R.handlePostP tPost Q_post snap (BitCodec.encode gq)) ∧
      (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
        InvPre x fuel₁ snap →
        ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.chDoneP tCD Q_cd.qTotal
            (bankSz w) (ansBudgetSum bPrim ansSlot)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ snap' => InvFin x snap') snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.chDoneP tCD
            (ansBudgetSum bPrim ansSlot) snap [b] ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansSlot
            R.chDoneP tCD Q_cd snap [b]) ∧
      (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
      (∀ (snap : RAMSnapshot R.r),
        InvFin x snap →
        ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.finishP tFin Q_fin.qTotal
            (bankSz w) (ansBudgetSum bPrim ansSlot)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.finishP tFin
            (ansBudgetSum bPrim ansSlot) snap [b] ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansSlot
            R.finishP tFin Q_fin snap [b])))


/-! ## §5. Two-Stage `SessCoin2Spec` & `SessAdv2Spec` Adapters (via `DynFsCompiledRedsStatic`) -/

private theorem ptBitsOf_le_of_fixed {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) : ptBitsOf Pt ≤ 512 := by
  obtain ⟨k, hk, hlen⟩ := hPtF
  change (BitCodec.encode (0 : Pt)).length ≤ 512
  rw [hlen]; exact hk

/-- Parameterized `SessCoin2Spec` adapter for `(dynFsCompiledReds …).prgRedZero m`. -/
theorem s2TwoStage_prgRedZero_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (_hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (_hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2))
    (hPhases : s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m) bPrim) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (sessPubQPred ℓ n_red) bPrim := by
  have hSt := (dynFsCompiledReds_static C encT w (pos_of_ramWordWindow hWin) n_red qep q
    hWin hℓ hW (ptBitsOf_le_of_fixed hPtF)).2.1 m hm
  exact
    { hr_lo := by change 6 ≤ 16; decide
      hr_hi := by change 16 ≤ 256; decide
      hProgBits := hSt.1
      hProgLen := hSt.2
      hPhases := hPhases }

theorem s2TwoStage_prgRedZero {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2))
    (hPhases : s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (fun pq => sessAllPrimCap ℓ pq.1)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_prgRedZero_at hWin hℓ hW hPtF C encT (fun pq => sessAllPrimCap ℓ pq.1)
    (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)
    (fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho) hm hPhases

/-- Parameterized `SessCoin2Spec` adapter for `(dynFsCompiledReds …).prgRedAuth m`. -/
theorem s2TwoStage_prgRedAuth_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (_hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (_hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2))
    (hPhases : s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m) bPrim) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (sessPubQPred ℓ n_red) bPrim := by
  have hSt := (dynFsCompiledReds_static C encT w (pos_of_ramWordWindow hWin) n_red qep q
    hWin hℓ hW (ptBitsOf_le_of_fixed hPtF)).2.2.2.2.2.2.2.1 m hm
  exact
    { hr_lo := by change 6 ≤ 16; decide
      hr_hi := by change 16 ≤ 256; decide
      hProgBits := hSt.1
      hProgLen := hSt.2
      hPhases := hPhases }

theorem s2TwoStage_prgRedAuth {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2))
    (hPhases : s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (fun pq => sessAllPrimCap ℓ pq.1)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_prgRedAuth_at hWin hℓ hW hPtF C encT (fun pq => sessAllPrimCap ℓ pq.1)
    (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)
    (fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho) hm hPhases

/-- Parameterized `SessAdv2Spec` adapter for `(dynFsCompiledReds …).multiRed la`. -/
theorem s2TwoStage_multiRed_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (_hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (_hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (_hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (_hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (la : Bool)
    (hAdv : s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la) bPrim) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ansSlot (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim := by
  have hSt := (dynFsCompiledReds_static C encT w (pos_of_ramWordWindow hWin) n_red qep q
    hWin hℓ hW (ptBitsOf_le_of_fixed hPtF)).2.2.1 la
  exact
    { hr_lo := by change 6 ≤ 16; decide
      hr_hi := by change 16 ≤ 256; decide
      hProgBits := hSt.1
      hProgLen := hSt.2
      hQOutSem := hAdv.1
      hPhases := hAdv.2 }

theorem s2TwoStage_multiRed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la : Bool)
    (hAdv : s2TwoStage_AdvPhaseHyps ℓ Pt (sessSlotAnsCap ℓ) w n_red qep q primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (fun pq => sessAllPrimCap ℓ pq.1)) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_multiRed_at hWin hℓ hW hPtF C encT primImpl (sessSlotAnsCap ℓ)
    (fun gq => by rcases gq with ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp only [sessSlotAnsCap]; omega))
    (fun g₀ x => by cases g₀ <;> (dsimp only [sessSlotAnsCap, fsSlotAnsCap, slotOtccaWireBij]; omega))
    (fun pq => sessAllPrimCap ℓ pq.1) (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)
    (fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho) la hAdv

/-- Parameterized `SessAdv2Spec` adapter for `(dynFsCompiledReds …).multiRedAuth la`. -/
theorem s2TwoStage_multiRedAuth_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (_hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (_hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (_hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (_hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (la : Bool)
    (hAdv : s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la) bPrim) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ansSlot (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim := by
  have hSt := (dynFsCompiledReds_static C encT w (pos_of_ramWordWindow hWin) n_red qep q
    hWin hℓ hW (ptBitsOf_le_of_fixed hPtF)).2.2.2.2.2.2.2.2 la
  exact
    { hr_lo := by change 6 ≤ 16; decide
      hr_hi := by change 16 ≤ 256; decide
      hProgBits := hSt.1
      hProgLen := hSt.2
      hQOutSem := hAdv.1
      hPhases := hAdv.2 }

theorem s2TwoStage_multiRedAuth {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la : Bool)
    (hAdv : s2TwoStage_AdvPhaseHyps ℓ Pt (sessSlotAnsCap ℓ) w n_red qep q primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la)
      (fun pq => sessAllPrimCap ℓ pq.1)) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_multiRedAuth_at hWin hℓ hW hPtF C encT primImpl (sessSlotAnsCap ℓ)
    (fun gq => by rcases gq with ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp only [sessSlotAnsCap]; omega))
    (fun g₀ x => by cases g₀ <;> (dsimp only [sessSlotAnsCap, fsSlotAnsCap, slotOtccaWireBij]; omega))
    (fun pq => sessAllPrimCap ℓ pq.1) (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)
    (fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho) la hAdv

end PhaseSpecs

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage
