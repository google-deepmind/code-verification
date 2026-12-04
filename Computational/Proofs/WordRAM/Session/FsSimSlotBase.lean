/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK, envHd, and envTl appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSim1Inst  -- proof-setup: allow-public-import fsDelta and shared slot/phase definitions appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst and sessionClassesAbs appear in public signatures
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import SiteD and dynX appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso

/-!
# Shared Building Blocks for 1-Stage `SlotG` Simulations (`Session/FsSimSlotBase`, C6B)

**Not trusted.** Reusable Word-RAM simulation infrastructure shared by `slotSaltRed` (SESS-FS-2)
and `slotWireRed` (SESS-FS-4):

1. **`ExtR 7` / `ExtRC 7` & `compReq` bounds** for `fsEMF`, `slotOtccaQC`, `liftE`, `liftC`,
   `Comp.inlR`, and `reSampC` (`§1`).
2. **Phase deserializer & serializer certificates** for `SlotG Pt ℓ` (`fsSlotCC`):
   `valFitsW_slotQenc`, `desStep_slot`, and `serStep_slot_of_cap` (`§2`).
3. **`slotOtccaQC` & `fsCovPrimCode` `XQ` bounds** and `fsEMF` `opX` upper bounds via
   `compEMF_opTableOKSize` (`§3`).
4. **Domain/answer bit-length predicates** (`SlotAdBound`, `WireSaltCtBound`, `ChalBound`) and
   `slotQueryFit` / `fsCovPrimAns` extraction lemmas (`§4`).
5. **`SessOK` adapters** bridging `exactX` and `dynX` on `slotSiteD` plus `Comp.inlR`, `reSampC`,
   and branch helpers (`§5`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SlotG advWire fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (fsSlotCount)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp CostedReduction Env Expr
  GameCodec Iface OTCCATag Ops PK PlainT PtT Sig Ty U32 U64 U8 Var atomicFsOps atomicPureOps
  atomicSig derivedMsgKeysT liftRen lpubT lpubV salt32OfV salt32V signalParsedT slotAdOfV slotAdT
  slotAdV slotOtccaCodec slotOtccaTargetIface wireSaltCtOfV wireSaltCtT wireSaltCtV)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl symIn symOutInv)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl SampQTbl TEmbed
  guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_prod_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes
  exprReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_opTableOKSize compMFOpB
  compMFOpB_covers compMFTbl compMFTbl_bnd compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length encode_pk_length)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE_opX_some)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW exprFitsW gsupp
  opFitsK regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst
  otccaChalPrefix prefixedFlatSer_time_le regQ_ge13 sessDomSer sessDomSer_bits sessDomTy
  sessDom_tyFlat sessOpTagBits slotOtccaChalSer slotOtccaChalSer_bits slotOtccaDom_tyFlat tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB
  fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsSlotAnsCap fsSlotCC serNatOKP_of_nwTSerCode
  slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrInst (valFitsW_of_sLay_fits)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsEMF
  sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI flatNSer ofNSerI
  oneStageGameCodecCode slotQ_adm slotQ_layEnc slotRTSer slotRTSer_bits_inl slotRTSer_bits_inr
  tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn slotOtccaTargetIfaceR
  slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsCovPrimAns fsSlotPadA
  padDomCodec padPairCodec phaseDesCode_desOK_flat)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length fsDelta
  gsuppFiniteAll_of_padA inOK_of_len_le_slot natLeavesLt_of_natLeavesFit' nativeWire_decodeOut
  slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotAdOfV_slotAdV slotOtccaWireBij
  wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_stepN_des
  blockAt_stepN_ser nativeRC)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotBase

/-! ## 0. Hop-index guard lemma for `slotToHybridHopIndex` -/

theorem slotToHybridHopIndex_le (qR j : ℕ) (hj : j < fsSlotCount qR) :
    slotToHybridHopIndex qR j ≤ 2 * (qR + maxForwardJumps + 1) := by
  unfold fsSlotCount maxForwardJumps at hj
  unfold slotToHybridHopIndex maxForwardJumps
  split_ifs <;> omega

/-! ## 1. `ExtR 7` / `ExtRC 7` and `compReq` bounds -/

/-- Shorthand for the shared `E_full` (`fsEMF`) code table. -/
@[expose, reducible] def slotE (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) : ExtCode (atomicFsOps ℓ Pt C encT) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

/-- Shorthand for the padded `SlotG` target interface. -/
@[expose, reducible] def slotPadI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) :=
  fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)

/-- Shorthand for the shared `EC_slot` code table (`asmExtCodeC` over `slotOtccaQC`). -/
@[expose, reducible] def slotEC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    ExtCodeC (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw) :=
  asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw)
    (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode

theorem fsEMF_extR7 {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ExtR 7 (slotE ℓ Pt C encT w) := by
  have hbndParse := atomicSignalMsgParseTbl_bnd (ℓ := ℓ) (Pt := Pt) w hw64 (le_rfl : w ≤ w)
    (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)
  exact sumInl_extR
    (withInlineE_extR _ _
      (loopBase_extR' ℓ Pt)
      (TblBnd.orElse
        (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl)
        (hbndParse.mono (fun _ _ => le_rfl) le_rfl (by norm_num) (fun _ => Nat.zero_le _)))
      le_rfl)

theorem slotEC_extRC7 {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ExtRC 7 (slotEC ℓ Pt C encT w hw0 n) :=
  Computational.Proofs.WordRAM.Compile.ExtAssembleC.asmExtRC
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n)
    concreteCompMapCfmCode (by omega)
    (fsAdvSampCode_R ℓ Pt C encT (SlotG Pt ℓ) hw0 (by omega))
    ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _)
        · exact (by decide : 1 + 2 ≤ 7)
        · exact nomatch hs
        · exact (by decide : 1 + 2 ≤ 7)
        · exact (by decide : 1 + 2 ≤ 7)⟩
    (concreteCompMapCfmCode_R le_rfl)

theorem slotEC_sampX_eq {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (s x) :
    (slotEC ℓ Pt C encT w hw0 n).sampX s x = 6 := by
  exact congrArg (· + 6)
    (unifSampCodeR_XS
      (I := slotPadI ℓ Pt C encT w hw0)
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0)
      rfl s x)

theorem slotEC_queryX_eq {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (g x) :
    (slotEC ℓ Pt C encT w hw0 n).queryX g x = (slotOtccaQC ℓ Pt C encT w hw0 n).XQ g x + 6 :=
  rfl

/-- `exprReq` is preserved by `Expr.renameM`. -/
theorem exprReq_renameM {S : Sig} {O : Ops S} (E : ExtCode O) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprReq E (e.renameM ξ) = exprReq E e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op _ a => by simp only [Expr.renameM, exprReq, exprReq_renameM E ξ a]
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a
  | _, _, _, ξ, .not a | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a
  | _, _, _, ξ, .inr a | _, _, _, ξ, .some a | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ a]
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b | _, _, _, ξ, .eqN a b
  | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .appendL _ a b | _, _, _, ξ, .tget a b => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ a, exprReq_renameM E ξ b]
  | _, _, _, ξ, .letE a b | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b
  | _, _, _, ξ, .mapB _ a b => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ a, exprReq_renameM E (liftRen ξ) b]
  | _, _, _, ξ, .ite c a b | _, _, _, ξ, .tset c a b => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ c, exprReq_renameM E ξ a,
      exprReq_renameM E ξ b]
  | _, _, _, ξ, .caseOpt c a b => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ c, exprReq_renameM E ξ a,
      exprReq_renameM E (liftRen ξ) b]
  | _, _, _, ξ, .caseSum c a b => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ c, exprReq_renameM E (liftRen ξ) a,
      exprReq_renameM E (liftRen ξ) b]
  | _, _, _, ξ, .foldrB _ l z f => by
    simp only [Expr.renameM, exprReq, exprReq_renameM E ξ l, exprReq_renameM E ξ z,
      exprReq_renameM E (liftRen (liftRen ξ)) f]

/-- `compReq` is preserved by `Comp.renameM`. -/
theorem compReq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compReq E EC (c.renameM ξ) = compReq E EC c
  | _, _, _, ξ, .ret e | _, _, _, ξ, .sample _ e | _, _, _, ξ, .query _ e => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ e]
  | _, _, _, ξ, .bind c k => by
    simp only [Comp.renameM, compReq, compReq_renameM E EC ξ c,
      compReq_renameM E EC (liftRen ξ) k]
  | _, _, _, ξ, .ite b c d => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ b, compReq_renameM E EC ξ c,
      compReq_renameM E EC ξ d]
  | _, _, _, ξ, .caseOpt e n s => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ e, compReq_renameM E EC ξ n,
      compReq_renameM E EC (liftRen ξ) s]
  | _, _, _, ξ, .caseSum e l r => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ e,
      compReq_renameM E EC (liftRen ξ) l, compReq_renameM E EC (liftRen ξ) r]
  | _, _, _, ξ, .iter _ e body | _, _, _, ξ, .findM _ e body | _, _, _, ξ, .anyM _ e body
  | _, _, _, ξ, .mapM _ e body => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ e,
      compReq_renameM E EC (liftRen ξ) body]
  | _, _, _, ξ, .consumeFirstM _ l p mk => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ l,
      compReq_renameM E EC (liftRen ξ) p, exprReq_renameM E (liftRen ξ) mk]
  | _, _, _, ξ, .foldM _ l z f => by
    simp only [Comp.renameM, compReq, exprReq_renameM E ξ l, exprReq_renameM E ξ z,
      compReq_renameM E EC (liftRen (liftRen ξ)) f]

/-- Static frame bound for `exprNodes` after `liftE`, bounded linearly in `exprNodes e`. -/
theorem compNodes_liftE_le_of_post {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      exprNodes (((tbl o).get h).postE Γ) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compNodes (liftE I Emb tbl stbl e) ≤ 25 * exprNodes e := by
  have hren : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp O (withOpQ I Emb tbl stbl) Γ t), compNodes (c.renameM ξ) = compNodes c := by
    intro Γ Δ t ξ c
    have hex : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
        exprNodes (e.renameM ξ) = exprNodes e := by
      intro Γ Δ t ξ e
      induction e generalizing Δ <;> simp only [Expr.renameM, exprNodes, *]
    induction c generalizing Δ <;> simp only [Comp.renameM, compNodes, *]
  have hguard : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I Emb tbl stbl) Γ t) (k : ℕ),
      1 + exprNodes e ≤ k → compNodes c ≤ k → compNodes (guardQ tbl e c) ≤ k := by
    intro Γ t e c k he hc
    dsimp only [guardQ]
    split_ifs <;> [exact he; exact hc]
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [liftE, compNodes, exprNodes]; omega
  | op o a iha =>
    rename_i Γ0
    dsimp only [liftE]
    split_ifs with h
    · have hp : exprNodes (((tbl o).get h).postE Γ0) ≤ 4 := hpost o h Γ0
      simp only [compNodes, exprNodes] at iha ⊢
      have : 1 + compNodes (liftE I Emb tbl stbl a) + (1 + (1 + 1) + (1 + exprNodes (((tbl o).get h).postE Γ0))) ≤
          25 * (1 + exprNodes a) := by omega
      exact this
    · refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
      simp only [compNodes, exprNodes] at iha ⊢; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes] at iha ⊢; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, Comp.wk1, hren] at iha ihb ⊢; omega
  | letE a b iha ihb =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes] at iha ihb ⊢; omega
  | ite c a b ihc iha ihb =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, Comp.wk1, hren] at ihc iha ihb ⊢; omega
  | caseOpt e n s ihe ihn ihs =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, Comp.wk1, hren] at ihe ihn ihs ⊢; omega
  | caseSum e l r ihe ihl ihr =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, hren] at ihe ihl ihr ⊢; omega
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, hren] at ihl ihp ⊢; omega
  | foldrB _ l z f ihl ihz ihf =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, Comp.wk2, hren] at ihl ihz ihf ⊢; omega
  | tset m i a ihm ihi iha =>
    dsimp only [liftE]
    refine hguard _ _ _ (by simp only [exprNodes]; omega) ?_
    simp only [compNodes, exprNodes, Comp.wk1, Comp.wk2, hren] at ihm ihi iha ⊢; omega

/-- Helper showing `exprNodes (postE)` is `1` for every tabled op of `fsTbl`. -/
theorem fsTbl_postE_nodes {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (SessionPrim.sessPrimSpec ℓ Pt) T')
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTbl ℓ Pt pe C encT o).isSome = true)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    exprNodes (((fsTbl ℓ Pt pe C encT o).get h).postE Γ) ≤ 4 := by
  rcases o with _ | ptOp | symOp
  · exact nomatch h
  · cases ptOp
    show exprNodes ((Expr.var .zero : Expr (atomicFsOps ℓ Pt C encT) _ _)) ≤ 4
    simp only [exprNodes]; omega
  · show exprNodes ((Expr.var .zero : Expr (atomicFsOps ℓ Pt C encT) _ _)) ≤ 4
    simp only [exprNodes]; omega


/-- Convenience `LayoutOK` discharge directly from `compReq ≤ 2 ^ 15 - fsDst`. -/
theorem layoutOK_of_compReq_le {ℓ n req : ℕ} (hreq : req ≤ 32764) :
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst req := by
  refine ⟨by decide, by unfold fsHB fsFB; omega, ?_⟩
  unfold fsHB fsFB fsDst; omega

/-! ## 2. `SlotG` Phase Deserializer, Query Fit, & Serializer Certificates -/

theorem natLeavesLt_slotQenc {Pt : Type} [BitCodec Pt] {ℓ w : ℕ}
    (t : (SlotG Pt ℓ).Domain)
    (hNat : natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) :
    NatLeavesLt (2 ^ w) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) :=
  natLeavesLt_of_natLeavesFit' (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm) _ hNat

theorem valFitsW_slotQenc {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (SlotG Pt ℓ).Domain)
    (hqf : slotQueryFit ℓ n t)
    (hNat : natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) :
    ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) := by
  refine valFitsW_of_sLay_fits (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm) _
    (natLeavesLt_slotQenc t hNat) ?_
  rw [← sLayPt_layEnc_eq_sLay, slotQ_layEnc]
  have hle : (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n := by
    cases t with
    | inl _ => simp only [slotQueryFit, sessSendMaxSlot, sessQueryMaxSlot] at hqf ⊢; omega
    | inr _ => exact hqf
  exact (inOK_of_len_le_slot hWin hℓ hW (BitCodec.encode t) hle).1

/-- Reusable `desStep` proof for **any** `SlotG Pt ℓ` 1-stage reduction compiled under `fsSlotCC`. -/
theorem desStep_slot {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : Computational.Proofs.WordRAM.Session.WireSurjIso.WireSurj W I)
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := fsSlotCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) () ()).withBridge
      (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∃ InD : List Bool → (slotOtccaCodec ℓ Pt).Q.denote → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
            (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL.handle) 0
        (cc.desLen (slotOtccaCodec ℓ Pt).Q) (fsHB ℓ n) cc.tD (slotOtccaCodec ℓ Pt).Q InD ∧
      ∀ t, Q_in t → InD (ws.game.encQ t) ((slotOtccaCodec ℓ Pt).qenc t) ∧
        InOK w (fsHB ℓ n) (ws.game.encQ t) := by
  intro hw0 _ _ cc ws Q_in
  have hw192 : w ≤ 192 := hWin.2
  refine ⟨fun bs v => ∃ t : (SlotG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧
      v = (slotOtccaCodec ℓ Pt).qenc t, ?_, fun t ht => ⟨⟨t, ht, rfl, rfl⟩, ?_⟩⟩
  · have hblk := blockAt_stepN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
    dsimp only [cc, fsSlotCC, oneStageGameCodecCode] at hblk ⊢
    have hflat : tyFlat (slotOtccaCodec ℓ Pt).Q = true := rfl
    have hfc : flatDesConst (slotOtccaCodec ℓ Pt).Q ≤ 4096 := by
      simp only [flatDesConst]
      omega
    have hIn : ∀ (bs : List Bool) (v : (slotOtccaCodec ℓ Pt).Q.denote),
        (∃ t : (SlotG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧
          v = (slotOtccaCodec ℓ Pt).qenc t) →
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm)) v ∧
        ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q v ∧
        1 + (66 * bs.length + flatDesConst (slotOtccaCodec ℓ Pt).Q + w + 16) ≤ fsOtherTD ℓ n - 3 := by
      intro bs v ⟨t, ⟨hqf, hNat⟩, hbs, hv⟩
      subst hbs; subst hv
      have hle : (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n := by
        cases t with
        | inl _ => simp only [slotQueryFit, sessSendMaxSlot, sessQueryMaxSlot] at hqf ⊢; omega
        | inr _ => exact hqf
      refine ⟨(slotQ_layEnc t).symm, valFitsW_slotQenc hWin hℓ hW t hqf hNat, ?_⟩
      unfold sessQueryMaxSlot at hle; unfold fsOtherTD
      omega
    have key := phaseDesCode_desOK_flat
      (spec := wireSpec (fsPadIface ℓ Pt C encT W I))
      hw0 hPt (slotOtccaCodec ℓ Pt).Q slotQ_adm hflat RAMMacros.none _ 0 (fsHB ℓ n)
      (fsOtherTD ℓ n - 3) _ hIn hblk
    rwa [show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by unfold fsOtherTD; omega] at key
  · refine inOK_of_len_le_slot hWin hℓ hW _ ?_
    have hqf := ht.1
    change (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n
    cases t with
    | inl _ => simp only [slotQueryFit, sessSendMaxSlot, sessQueryMaxSlot] at hqf ⊢; omega
    | inr _ => exact hqf

/-- Output predicate for `slotRTSer`: tags match the `SlotG` query arm and `.enc` ciphertexts
satisfy `length ≤ fsSlotAnsCap ℓ .enc`. -/
@[expose] def SlotRespOK {Pt : Type} [BitCodec Pt] (ℓ : ℕ) (t : (SlotG Pt ℓ).Domain)
    (r : (slotOtccaCodec ℓ Pt).R.denote) : Prop :=
  match t, r with
  | .inl _, .inl o => (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc
  | .inr _, .inr _ => True
  | _, _ => False

theorem slotRTSer_time_le {Pt : Type} [BitCodec Pt] {ℓ w q : ℕ}
    (t : (SlotG Pt ℓ).Domain) (r : (slotOtccaCodec ℓ Pt).R.denote)
    (hr : SlotRespOK ℓ t r) :
    2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time r + 5) ≤ fsOtherTS ℓ q := by
  rcases t with _ | _ <;> rcases r with o | o
  · dsimp only [SlotRespOK] at hr
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.opt wireSaltCtT) rfl [true] o
    have hbits : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt wireSaltCtT)
        rfl [true]).bits o).length = (BitCodec.encode (o.map wireSaltCtOfV)).length :=
      congrArg List.length (slotRTSer_bits_inl (ℓ := ℓ) (Pt := Pt) w o)
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.opt wireSaltCtT) [true] ≤ 4096 :=
      Nat.le_of_ble_eq_true rfl
    dsimp only [slotRTSer, tserUntaggedSum, ofNSerI, flatNSer]
    have hnav : (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode ([] : List Bool)).length ≤
        16 := Nat.le_of_ble_eq_true rfl
    rw [hbits] at ht
    dsimp only [fsSlotAnsCap] at hr
    unfold fsOtherTS
    omega
  · exact False.elim hr
  · exact False.elim hr
  · have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.opt PlainT) rfl [true] o
    have hbits : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt PlainT)
        rfl [true]).bits o).length ≤ 8 * ℓ + 1 := by
      have hb : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt PlainT)
          rfl [true]).bits o).length = (BitCodec.encode o).length :=
        congrArg List.length (slotRTSer_bits_inr (ℓ := ℓ) (Pt := Pt) w o)
      rw [hb]
      cases o with
      | none => change 1 ≤ 8 * ℓ + 1; omega
      | some m =>
        change (true :: BitCodec.encode m).length ≤ 8 * ℓ + 1
        rw [List.length_cons, encode_vec8_length m]
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.opt PlainT) [true] ≤ 4096 :=
      Nat.le_of_ble_eq_true rfl
    dsimp only [slotRTSer, tserUntaggedSum, ofNSerI, flatNSer]
    have hnav : (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode ([] : List Bool)).length ≤
        16 := Nat.le_of_ble_eq_true rfl
    unfold fsOtherTS
    omega

/-- Generic `serStep` helper for any 1-stage `SlotG Pt ℓ` reduction compiled under `fsSlotCC`. -/
theorem serStep_slot_of_respOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.WordRAM.Session.WireSurjIso.WireSurj W I)
    (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (A : AnsPred (fsPadIface ℓ Pt C encT W I))
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool)
    (hlS : ∀ offs dst o,
      ((Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC RL.handle) offs dst
        o).length = compLen E EC RL.handle)
    (t : (SlotG Pt ℓ).Domain) (s : RL.σ.denote)
    (hResp : ∀ v ∈ gsupp (fsPadIface ℓ Pt C encT W I) A
      (wireEval RL.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
      SlotRespOK ℓ t v.1) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := fsSlotCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) () ()).withBridge
      (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ (P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop)
      (Out : List Bool → (slotOtccaCodec ℓ Pt).R.denote → Prop),
      (∀ v ∈ gsupp (fsPadIface ℓ Pt C encT W I) A
        (wireEval RL.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
            (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL.handle)
        (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5 + compLen E EC RL.handle + 7 + 2)
        (cc.serLen (slotOtccaCodec ℓ Pt).R) (fsHB ℓ n)
        (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) cc.tS (slotOtccaCodec ℓ Pt).R P_out
        (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem
          (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out ∧
      ∀ bs v, v ∈ gsupp (fsPadIface ℓ Pt C encT W I) A
        (wireEval RL.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
        Out bs v.1 → ws.game.decR t bs = (slotOtccaCodec ℓ Pt).rdec t v.1 := by
  intro hw0 _ _ cc ws
  let S0 := slotRTSer (ℓ := ℓ) (Pt := Pt) w
  refine ⟨SlotRespOK ℓ t, fun bs r => bs = S0.bits r, hResp, ?_, fun bs v hv hbs => ?_⟩
  · have hblk := blockAt_stepN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
      (hlS [0, 1] fsDst (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5))
    dsimp only [cc, fsSlotCC, oneStageGameCodecCode] at hblk ⊢
    exact serNatOKP_of_nwTSerCode hw0 S0 (fun r hr => slotRTSer_time_le t r hr) hblk
  · have hr := hResp v hv
    subst hbs
    have hL := slotG_range_lawful (ℓ := ℓ) hPtL t
    rcases t with t0 | t0 <;> rcases v with ⟨o | o, _⟩
    · have hbits : S0.bits (.inl o) =
          (OracleRangeCodec.codec (G := SlotG Pt ℓ) (Sum.inl t0)).encode (o.map wireSaltCtOfV) :=
        slotRTSer_bits_inl w o
      change (@MainSecurity.RAMBound.nativeWire _
        (OracleRangeCodec.codec (G := SlotG Pt ℓ) (Sum.inl t0))
        (default : (SlotG Pt ℓ).Range (Sum.inl t0))).decodeOut (S0.bits (.inl o)) = _
      rw [hbits]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (Sum.inl t0)) hL _
        (o.map wireSaltCtOfV)
    · exact False.elim hr
    · exact False.elim hr
    · have hbits : S0.bits (.inr o) =
          (OracleRangeCodec.codec (G := SlotG Pt ℓ) (Sum.inr t0)).encode o :=
        slotRTSer_bits_inr w o
      change (@MainSecurity.RAMBound.nativeWire _
        (OracleRangeCodec.codec (G := SlotG Pt ℓ) (Sum.inr t0))
        (default : (SlotG Pt ℓ).Range (Sum.inr t0))).decodeOut (S0.bits (.inr o)) = _
      rw [hbits]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (Sum.inr t0)) hL _ o

/-! ## 3. `fsEMF` `opX` bounds and `slotOtccaQC` / `fsCovPrimCode` `XQ` bounds -/

/-- For every `compMFOpB`-covered pure op, `slotE.opX (.inl o) x` matches `compEMF` and satisfies
`1377 * cost + 1377 * compSz`. -/
theorem slotE_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (o : AtomicPureOp) (ho : compMFOpB o = true)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    (slotE ℓ Pt C encT w).opX (.inl o) x ≤
      1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o x := by
  have hc := compMFOpB_covers ℓ Pt w hw64 o ho
  have heq : (slotE ℓ Pt C encT w).opX (.inl o) x = (compEMF ℓ Pt w).opX o x := by
    cases hio : compMFTbl ℓ Pt w o with
    | none => exact absurd hio hc
    | some io =>
      have hor : (compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w) o = some io := by
        simp [InlineTbl.orElse, hio]
      change (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w))).opX o x =
        (inlineE (compMFTbl ℓ Pt w)).opX o x
      unfold inlineE
      rw [withInlineE_opX_some _ _ hor, withInlineE_opX_some _ _ hio]
  rw [heq]
  exact compEMF_opTableOKSize ℓ Pt w hw64 o hc x

theorem slotOtccaQC_XQ_chal_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (g₀ : OTCCATag)
    (x : ((slotOtccaTargetIface ℓ Pt).dom g₀).denote) :
    (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr g₀))) x ≤
      97 * (BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ g₀ x : (SlotG Pt ℓ).Domain)).length +
        67 * fsSlotAnsCap ℓ g₀ + 2 ^ 18 := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([true] ++ otccaChalPrefix g₀) ((slotOtccaTargetIface ℓ Pt).dom g₀)
    (slotOtccaDom_tyFlat g₀) x
  have hbits : ((slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length =
      1 + (BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ g₀ x : (SlotG Pt ℓ).Domain)).length := by
    rw [slotOtccaChalSer_bits (Pt := Pt) (ℓ := ℓ) w regQ_ge13 [true] g₀ x,
      List.length_append, List.length_singleton]
  have hfc : flatTimeConst ((slotOtccaTargetIface ℓ Pt).dom g₀) [] ≤ 2 ^ 13 := by
    cases g₀ <;> exact Nat.le_of_ble_eq_true rfl
  change 2 * (5 + (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x + 5) +
      (((slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length +
        fsSlotAnsCap ℓ g₀) + 4 + (66 * fsSlotAnsCap ℓ g₀ + 2 ^ 16) + 12 ≤ _
  change (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
    48 * ((slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length +
      flatTimeConst ((slotOtccaTargetIface ℓ Pt).dom g₀) [] at ht
  omega

theorem fsCovPrimCode_XQ_ptEnc_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inl .ptEncPk))).isSome = true)
    (x : Pt) :
    (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inl .ptEncPk), h⟩)) x ≤ 2 ^ 20 := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([false] ++ sessOpTagBits .ptEnc) (sessDomTy ℓ Pt .ptEnc) rfl x
  have hbits : ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits x).length ≤
      600 := by
    erw [sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl x]
    change ([false] ++ (BitCodec.encode (3 : ℕ) ++ BitCodec.encode x)).length ≤ 600
    have htag : (BitCodec.encode (3 : ℕ)).length ≤ 16 :=
      (encode_nat_length_le 3).trans (Nat.le_of_ble_eq_true rfl)
    have hxl : (BitCodec.encode x).length = ptBitsOf Pt := hPtEq x
    rw [List.length_append, List.length_append, List.length_singleton, hxl]
    omega
  have hfc : flatTimeConst (sessDomTy ℓ Pt .ptEnc) [] ≤ 1024 := Nat.le_of_ble_eq_true rfl
  change 2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).time x + 5) +
      (((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits x).length +
        fsPrimAnsCap ℓ n .ptEnc) + 4 + (66 * fsPrimAnsCap ℓ n .ptEnc + 2 ^ 16) + 12 ≤ 2 ^ 20
  change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).time x ≤
    48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits x).length +
      flatTimeConst (sessDomTy ℓ Pt .ptEnc) [] at ht
  dsimp only [fsPrimAnsCap]
  omega

theorem fsCovPrimCode_XQ_sym_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (symOp : AtomicSymOp)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr symOp))).isSome = true)
    (x : (sessDomTy ℓ Pt (.sym symOp)).denote) :
    (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inr symOp), h⟩)) x ≤
      97 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).bits x).length +
        67 * fsPrimAnsCap ℓ n (.sym symOp) +
        2 * flatTimeConst (sessDomTy ℓ Pt (.sym symOp)) [] + 2 ^ 17 := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([false] ++ sessOpTagBits (.sym symOp)) (sessDomTy ℓ Pt (.sym symOp))
    (sessDom_tyFlat (.sym symOp) rfl) x
  change 2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).time x +
        5) +
      (((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).bits x).length +
        fsPrimAnsCap ℓ n (.sym symOp)) + 4 +
      (66 * fsPrimAnsCap ℓ n (.sym symOp) + 2 ^ 16) + 12 ≤ _
  change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).time x ≤
    48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).bits x).length +
      flatTimeConst (sessDomTy ℓ Pt (.sym symOp)) [] at ht
  omega

theorem sessDomSer_sym_bits_len {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (symOp : AtomicSymOp)
    (x : (sessDomTy ℓ Pt (.sym symOp)).denote) :
    ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl).bits x).length =
      1 + (BitCodec.encode (SessionPrim.SessOp.sym symOp)).length +
        (@BitCodec.encode (SessionPrim.symDom ℓ symOp)
          (SessionPrim.instBitCodecSessDom ℓ Pt (.sym symOp)) (symIn ℓ Pt symOp x)).length := by
  erw [sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym symOp) rfl x]
  change ([false] ++ (BitCodec.encode (SessionPrim.SessOp.sym symOp) ++
    (SessionPrim.instBitCodecSessDom ℓ Pt (.sym symOp)).encode (symIn ℓ Pt symOp x))).length = _
  simp only [List.length_append, List.length_singleton]
  omega

theorem flatTimeConst_sym_le {Pt : Type} [BitCodec Pt] (ℓ : ℕ) (symOp : AtomicSymOp) :
    flatTimeConst (sessDomTy ℓ Pt (.sym symOp)) [] ≤ 2 ^ 13 := by
  cases symOp with
  | hmacSha256Op _ => exact Nat.le_of_ble_eq_true rfl
  | _ => exact Nat.le_of_ble_eq_true rfl

private theorem encode_sessSym_nonHmac_len_le (o : AtomicSymOp)
    (hk : ∀ w, o ≠ .hmacSha256Op w) :
    (BitCodec.encode (SessionPrim.SessOp.sym o)).length ≤ 32 := by
  have h0 : (BitCodec.encode (0 : ℕ)).length ≤ 10 :=
    (encode_nat_length_le 0).trans (Nat.le_of_ble_eq_true (m := 10) rfl)
  have hbnd : ∀ k : ℕ, k ≤ 16 → (BitCodec.encode k).length ≤ 22 := by
    intro k hk
    refine (encode_nat_length_le k).trans ?_
    have : ReductionDsl.bits k ≤ 10 := by
      have hm : k < 2 ^ 5 := by omega
      exact (show ReductionDsl.bits k ≤ 5 from by
        interval_cases k <;> decide).trans (by decide)
    omega
  cases o with
  | hmacSha256Op w => exact absurd rfl (hk w)
  | sessionKeyPairGen =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .sessionKeyPairGen + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .sessionKeyPairGen + 1) (by decide)
    omega
  | sessionRootCreateChain =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .sessionRootCreateChain + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .sessionRootCreateChain + 1) (by decide)
    omega
  | chainStep =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .chainStep + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .chainStep + 1) (by decide)
    omega
  | aes256EncBlock =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256EncBlock + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .aes256EncBlock + 1) (by decide)
    omega
  | aes256DecBlock =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256DecBlock + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .aes256DecBlock + 1) (by decide)
    omega
  | deriveMsgKeys =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .deriveMsgKeys + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .deriveMsgKeys + 1) (by decide)
    omega
  | aes256CbcEnc =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256CbcEnc + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .aes256CbcEnc + 1) (by decide)
    omega
  | aes256CbcDec =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256CbcDec + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .aes256CbcDec + 1) (by decide)
    omega
  | signalMsgEncode =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .signalMsgEncode + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .signalMsgEncode + 1) (by decide)
    omega
  | signalMsgVerifyMac =>
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .signalMsgVerifyMac + 1)).length ≤ 32
    rw [List.length_append]
    have h1 := hbnd (SessionPrim.symOpList.idxOf .signalMsgVerifyMac + 1) (by decide)
    omega

theorem slotEC_sym_XQ_deriveMsgKeys {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .deriveMsgKeys))).isSome = true)
    (x : (sessDomTy ℓ Pt (.sym .deriveMsgKeys)).denote) :
    (slotEC ℓ Pt C encT w hw0 n).queryX (.inl (.inl ⟨.inr (.inr .deriveMsgKeys), h⟩)) x ≤
      2 ^ 20 := by
  change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inr .deriveMsgKeys), h⟩)) x + 6 ≤
    2 ^ 20
  have hx := fsCovPrimCode_XQ_sym_le (n := n) hw0 C encT .deriveMsgKeys h x
  have hb := sessDomSer_sym_bits_len (Pt := Pt) (ℓ := ℓ) (w := w) .deriveMsgKeys x
  have htag := encode_sessSym_nonHmac_len_le .deriveMsgKeys (fun _ hc => nomatch hc)
  have hfc := flatTimeConst_sym_le (Pt := Pt) ℓ .deriveMsgKeys
  rcases x with ⟨seed, ctr, os⟩
  have hlen : (@BitCodec.encode _ (SessionPrim.instBitCodecSessDom ℓ Pt (.sym .deriveMsgKeys))
      (symIn ℓ Pt .deriveMsgKeys (seed, ctr, os))).length ≤ 600 := by
    cases os with
    | none =>
      change (BitCodec.encode seed ++ (BitCodec.encode ctr ++ [false])).length ≤ 600
      rw [List.length_append, List.length_append, List.length_singleton,
        encode_bitVec_length seed, encode_bitVec_length ctr]; omega
    | some s =>
      change (BitCodec.encode seed ++ (BitCodec.encode ctr ++ (true :: BitCodec.encode s))).length ≤ 600
      rw [List.length_append, List.length_append, List.length_cons,
        encode_bitVec_length seed, encode_bitVec_length ctr, encode_bitVec_length s]; omega
  dsimp only [fsPrimAnsCap] at hx
  omega

theorem slotEC_sym_XQ_aes256CbcEnc {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .aes256CbcEnc))).isSome = true)
    (x : (sessDomTy ℓ Pt (.sym .aes256CbcEnc)).denote) :
    (slotEC ℓ Pt C encT w hw0 n).queryX (.inl (.inl ⟨.inr (.inr .aes256CbcEnc), h⟩)) x ≤
      2400 * ℓ + 2 ^ 23 := by
  change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inr .aes256CbcEnc), h⟩)) x + 6 ≤
    2400 * ℓ + 2 ^ 23
  have hx := fsCovPrimCode_XQ_sym_le (n := n) hw0 C encT .aes256CbcEnc h x
  have hb := sessDomSer_sym_bits_len (Pt := Pt) (ℓ := ℓ) (w := w) .aes256CbcEnc x
  have htag := encode_sessSym_nonHmac_len_le .aes256CbcEnc (fun _ hc => nomatch hc)
  have hfc := flatTimeConst_sym_le (Pt := Pt) ℓ .aes256CbcEnc
  rcases x with ⟨k, iv, m⟩
  have hlen : (@BitCodec.encode _ (SessionPrim.instBitCodecSessDom ℓ Pt (.sym .aes256CbcEnc))
      (symIn ℓ Pt .aes256CbcEnc (k, iv, m))).length = 256 + 128 + 8 * ℓ := by
    change (BitCodec.encode k ++ (BitCodec.encode iv ++ BitCodec.encode m)).length = _
    rw [List.length_append, List.length_append, encode_bitVec_length k, encode_bitVec_length iv,
      encode_vec8_length m]
    omega
  dsimp only [fsPrimAnsCap] at hx
  omega

theorem slotEC_sym_XQ_aes256CbcDec {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .aes256CbcDec))).isSome = true)
    (x : (sessDomTy ℓ Pt (.sym .aes256CbcDec)).denote) :
    (slotEC ℓ Pt C encT w hw0 n).queryX (.inl (.inl ⟨.inr (.inr .aes256CbcDec), h⟩)) x ≤
      97 * (9 * x.2.2.length + 1) + 603 * ℓ + 2 ^ 20 := by
  change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inr .aes256CbcDec), h⟩)) x + 6 ≤
    97 * (9 * x.2.2.length + 1) + 603 * ℓ + 2 ^ 20
  have hx := fsCovPrimCode_XQ_sym_le (n := n) hw0 C encT .aes256CbcDec h x
  have hb := sessDomSer_sym_bits_len (Pt := Pt) (ℓ := ℓ) (w := w) .aes256CbcDec x
  have htag := encode_sessSym_nonHmac_len_le .aes256CbcDec (fun _ hc => nomatch hc)
  have hfc := flatTimeConst_sym_le (Pt := Pt) ℓ .aes256CbcDec
  rcases x with ⟨k, iv, ct⟩
  have hlen : (@BitCodec.encode _ (SessionPrim.instBitCodecSessDom ℓ Pt (.sym .aes256CbcDec))
      (symIn ℓ Pt .aes256CbcDec (k, iv, ct))).length = 256 + 128 + (9 * ct.length + 1) := by
    change (BitCodec.encode k ++ (BitCodec.encode iv ++ BitCodec.encode ct)).length = _
    rw [List.length_append, List.length_append, encode_bitVec_length k, encode_bitVec_length iv,
      encode_bytes_length ct]
    omega
  dsimp only [fsPrimAnsCap] at hx ⊢
  omega

theorem slotEC_sym_XQ_signalMsgEncode {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .signalMsgEncode))).isSome = true)
    (x : (sessDomTy ℓ Pt (.sym .signalMsgEncode)).denote)
    (hct : 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16)
    (hpq : x.2.2.1.length ≤ 96)
    (haddr : ∀ ad ∈ x.2.2.2.1, ad.length ≤ 128) :
    (slotEC ℓ Pt C encT w hw0 n).queryX (.inl (.inl ⟨.inr (.inr .signalMsgEncode), h⟩)) x ≤
      4000 * ℓ + 2 ^ 24 := by
  change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inr .signalMsgEncode), h⟩)) x + 6 ≤
    4000 * ℓ + 2 ^ 24
  have hx := fsCovPrimCode_XQ_sym_le (n := n) hw0 C encT .signalMsgEncode h x
  have hb := sessDomSer_sym_bits_len (Pt := Pt) (ℓ := ℓ) (w := w) .signalMsgEncode x
  have htag := encode_sessSym_nonHmac_len_le .signalMsgEncode (fun _ hc => nomatch hc)
  have hfc := flatTimeConst_sym_le (Pt := Pt) ℓ .signalMsgEncode
  rcases x with ⟨⟨v, rk, ctr, pctr⟩, ct, pq, addrs, id1, id2, mk⟩
  have hadLen : (BitCodec.encode addrs).length ≤ 1200 := by
    cases addrs with
    | none => change 1 ≤ 1200; omega
    | some ad =>
      have had := haddr ad rfl
      change (true :: BitCodec.encode ad).length ≤ 1200
      rw [List.length_cons, encode_bytes_length]; omega
  have hlen : (@BitCodec.encode _ (SessionPrim.instBitCodecSessDom ℓ Pt (.sym .signalMsgEncode))
      (symIn ℓ Pt .signalMsgEncode ((v, rk, ctr, pctr), ct, pq, addrs, id1, id2, mk))).length ≤
      24 * ℓ + 2 ^ 16 + 3500 := by
    change ((((BitCodec.encode v ++ (BitCodec.encode rk ++ (BitCodec.encode ctr ++
      BitCodec.encode pctr))) ++ (BitCodec.encode ct ++ (BitCodec.encode pq ++
      (BitCodec.encode addrs ++ (BitCodec.encode id1 ++ (BitCodec.encode id2 ++
      BitCodec.encode mk)))))))).length ≤ _
    repeat rw [List.length_append]
    rw [encode_bitVec_length v, encode_pk_length rk, encode_bitVec_length ctr,
      encode_bitVec_length pctr, encode_bytes_length ct, encode_bytes_length pq,
      encode_idKey_length id1, encode_idKey_length id2, encode_bitVec_length mk]
    dsimp only at hct hpq
    omega
  dsimp only [fsPrimAnsCap] at hx
  omega

theorem slotEC_sym_XQ_signalMsgVerifyMac {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .signalMsgVerifyMac))).isSome = true)
    (x : (sessDomTy ℓ Pt (.sym .signalMsgVerifyMac)).denote) :
    (slotEC ℓ Pt C encT w hw0 n).queryX (.inl (.inl ⟨.inr (.inr .signalMsgVerifyMac), h⟩)) x ≤
      97 * (9 * x.1.length + 1 +
        (match x.2.1 with | none => 1 | some ad => 9 * ad.length + 2)) + 2 ^ 20 := by
  rcases x with ⟨fw, addrs, id1, id2, mk⟩
  change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inr .signalMsgVerifyMac), h⟩))
      (fw, addrs, id1, id2, mk) + 6 ≤
    97 * (9 * fw.length + 1 +
      (match addrs with | none => 1 | some ad => 9 * ad.length + 2)) + 2 ^ 20
  have hx := fsCovPrimCode_XQ_sym_le (n := n) hw0 C encT .signalMsgVerifyMac h
    (fw, addrs, id1, id2, mk)
  have hb := sessDomSer_sym_bits_len (Pt := Pt) (ℓ := ℓ) (w := w) .signalMsgVerifyMac
    (fw, addrs, id1, id2, mk)
  have htag := encode_sessSym_nonHmac_len_le .signalMsgVerifyMac (fun _ hc => nomatch hc)
  have hfc := flatTimeConst_sym_le (Pt := Pt) ℓ .signalMsgVerifyMac
  have hadLen : (BitCodec.encode addrs).length =
      match addrs with | none => 1 | some ad => 9 * ad.length + 2 := by
    cases addrs with
    | none => rfl
    | some ad =>
      change (true :: BitCodec.encode ad).length = _
      rw [List.length_cons, encode_bytes_length]
  have hlen : (@BitCodec.encode _ (SessionPrim.instBitCodecSessDom ℓ Pt (.sym .signalMsgVerifyMac))
      (symIn ℓ Pt .signalMsgVerifyMac (fw, addrs, id1, id2, mk))).length =
      (9 * fw.length + 1) + (BitCodec.encode addrs).length + 256 + 256 + 256 := by
    change (BitCodec.encode fw ++ (BitCodec.encode addrs ++ (BitCodec.encode id1 ++
      (BitCodec.encode id2 ++ BitCodec.encode mk)))).length = _
    repeat rw [List.length_append]
    rw [encode_bytes_length fw, encode_idKey_length id1, encode_idKey_length id2,
      encode_bitVec_length mk]
    omega
  dsimp only [fsPrimAnsCap] at hx ⊢
  rcases addrs with _ | ad <;> (dsimp only at hadLen hlen hx hb ⊢; rw [hadLen] at hlen; omega)

/-! ## 4. Bit-length & Reachability Predicates (`SlotAdBound`, `WireSaltCtBound`, `ChalBound`) -/

/-- Encoded-bytes bound on the variable-length fields (`pq`, `addrs`) of a `slotAdT` value. -/
@[expose] def SlotAdBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * a.2.2.2.1.length + 1 ≤ cap ∧
  (∀ ad ∈ a.2.2.2.2.2, 9 * ad.length + 1 ≤ cap)

/-- Encoded-bytes bound on the ciphertext slice `ser` of a `wireSaltCtT` value. -/
@[expose] def WireSaltCtBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * c.1.1.length + 1 ≤ cap

/-- Reachable bound on a stored `Option (slotAdT × wireSaltCtT)` challenge pair (`ca, ce`). -/
@[expose] def ChalBound {ℓ : ℕ} {Pt : Type}
    (chal : Option ((slotAdT (ℓ := ℓ) (Pt := Pt)).denote ×
      (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  match chal with
  | none => True
  | some (ca, ce) =>
    SlotAdBound (sessSendMaxSlot ℓ) ca ∧ WireSaltCtBound (fsSlotAnsCap ℓ .enc) ce

theorem encode_wireSaltCtOfV_len {ℓ : ℕ} {Pt : Type}
    (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (BitCodec.encode (wireSaltCtOfV c)).length = 9 * c.1.1.length + 1 + 64 + 256 := by
  rcases c with ⟨⟨ser, tag⟩, s⟩
  change (BitCodec.encode ((ser, tag), salt32OfV s)).length = _
  rw [encode_prod_len, encode_prod_len, encode_bytes_length, encode_bitVec_length]
  have hs : (BitCodec.encode (salt32OfV s)).length = 256 := encode_vec8_length _
  rw [hs]

theorem slotAdBound_of_enc_len {Pt : Type} [BitCodec Pt] {ℓ cap : ℕ}
    (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (slotAdOfV a)).length ≤ cap) :
    SlotAdBound cap a := by
  rcases a with ⟨i, ⟨t, T?⟩, pn, pq, s, addrs⟩
  have heq : (BitCodec.encode (slotAdOfV (ℓ := ℓ) (Pt := Pt) (i, ((t, T?), (pn, pq, s, addrs))))).length =
      (BitCodec.encode i).length +
      ((BitCodec.encode (t, T?)).length +
        ((BitCodec.encode pn).length +
          ((9 * pq.length + 1) + ((BitCodec.encode (salt32OfV s)).length +
            (BitCodec.encode addrs).length)))) := by
    change (BitCodec.encode i ++ (BitCodec.encode (t, T?) ++
      (BitCodec.encode pn ++ (BitCodec.encode pq ++ (BitCodec.encode (salt32OfV s) ++
        BitCodec.encode addrs))))).length = _
    simp only [List.length_append]
    rw [encode_bytes_length pq]
  refine ⟨by change 9 * pq.length + 1 ≤ cap; omega, fun ad had => ?_⟩
  cases addrs with
  | none => cases had
  | some ad' =>
    have hmem : ad' = ad := Option.some.inj had
    subst hmem
    have hadL : (BitCodec.encode (some ad' : Option Bytes)).length = 1 + (9 * ad'.length + 1) := by
      change (true :: BitCodec.encode ad').length = _
      rw [List.length_cons, encode_bytes_length]; omega
    rw [heq, hadL] at h
    omega

theorem slotQueryFit_enc_bound {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (m : Plain ℓ) (hqf : slotQueryFit ℓ n (.inl (a, m))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessSendMaxSlot ℓ) (slotAdV (ℓ := ℓ) (Pt := Pt) a) := by
  apply slotAdBound_of_enc_len
  rw [slotAdOfV_slotAdV]
  dsimp only [slotQueryFit] at hqf
  have h1 : (BitCodec.encode (Sum.inl (a, m) : (SlotG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (a, m)).length := encode_sum_inl_len _
  have h2 : (BitCodec.encode (a, m)).length =
      (BitCodec.encode a).length + (BitCodec.encode m).length := encode_prod_len _
  omega

theorem slotQueryFit_dec_bound {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (hqf : slotQueryFit ℓ n (.inr (a, c))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessQueryMaxSlot ℓ n) (slotAdV (ℓ := ℓ) (Pt := Pt) a) ∧
      WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (sessQueryMaxSlot ℓ n) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) := by
  dsimp only [slotQueryFit] at hqf
  have h1 : (BitCodec.encode (Sum.inr (a, c) : (SlotG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (a, c)).length := encode_sum_inr_len _
  have h2 : (BitCodec.encode (a, c)).length =
      (BitCodec.encode a).length + (BitCodec.encode c).length := encode_prod_len _
  refine ⟨slotAdBound_of_enc_len (ℓ := ℓ) (Pt := Pt) _ (by rw [slotAdOfV_slotAdV]; omega), ?_⟩
  have hc := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
  rw [wireSaltCtOfV_wireSaltCtV] at hc
  change 9 * (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n
  omega

theorem slotQueryFit_dec_sum_bound {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (hqf : slotQueryFit ℓ n (.inr (a, c))) :
    (BitCodec.encode a).length + (BitCodec.encode c).length ≤ sessQueryMaxSlot ℓ n := by
  dsimp only [slotQueryFit] at hqf
  have h1 : (BitCodec.encode (Sum.inr (a, c) : (SlotG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (a, c)).length := encode_sum_inr_len _
  have h2 : (BitCodec.encode (a, c)).length =
      (BitCodec.encode a).length + (BitCodec.encode c).length := encode_prod_len _
  omega

theorem fsCovPrimAns_aes256CbcEnc_len {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    {C : Crypto} {encT : Pt → PublicKey}
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .aes256CbcEnc))).isSome = true)
    (y : Bytes) (hy : fsCovPrimAns ℓ Pt n ⟨.inr (.inr .aes256CbcEnc), h⟩ y) :
    9 * y.length + 1 ≤ 24 * ℓ + 2 ^ 16 := by
  change (BitCodec.encode y).length ≤ 24 * ℓ + 2 ^ 16 at hy
  rwa [encode_bytes_length] at hy

theorem fsCovPrimAns_signalMsgEncode_len {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    {C : Crypto} {encT : Pt → PublicKey}
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr .signalMsgEncode))).isSome = true)
    (y : Bytes) (hy : fsCovPrimAns ℓ Pt n ⟨.inr (.inr .signalMsgEncode), h⟩ y) :
    9 * y.length + 1 ≤ 24 * ℓ + 2 ^ 16 := by
  change (BitCodec.encode y).length ≤ 24 * ℓ + 2 ^ 16 at hy
  rwa [encode_bytes_length] at hy

theorem slotPadA_enc_respOK {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote)
    (y : Option (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hy : fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr .enc))) x y) :
    (BitCodec.encode (y.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc := by
  dsimp only [fsSlotPadA] at hy
  rw [sLayPt_layEnc_eq_sLay] at hy
  have heq : layEnc (aEnc ℓ Pt) (Computational.Proofs.WordRAM.Native.SessLay.sLay ℓ Pt
      ((slotOtccaTargetIface ℓ Pt).cod .enc) (adm_noTbl _ (slotOtccaCod_adm .enc))) y =
      BitCodec.encode (y.map wireSaltCtOfV) :=
    Computational.Proofs.WordRAM.Native.SessAnsBridge.sLay_opt_map_layEnc _ wireSaltCtOfV
      (fun c => Computational.Proofs.WordRAM.Native.SessAnsBridge.sLay_wireSaltCt_layEnc _ c) y
  rw [heq] at hy
  exact hy

theorem fits_opFitsK_of_headroom {ℓ w n qep q k : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) :
    Fits w (opFitsK * w * k) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have ho : opFitsK = 16 := rfl
  rw [ho]
  exact lt_of_le_of_lt (by nlinarith) h48

theorem fits_bytes_of_len {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (bs : Bytes) (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (BitCodec.encode bs).length := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  rw [encode_bytes_length]
  have h1 : 1 ≤ 1024 * w := by omega
  exact lt_of_le_of_lt (hbs.trans (Nat.le_mul_of_pos_left _ h1)) h48

theorem fits_of_lt_2p64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)


theorem valFitsW_pk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (pk : PublicKey) :
    ValFitsW w (aEnc ℓ Pt) PK pk := by
  show Fits w (BitCodec.encode pk).length
  rw [encode_pk_length]
  exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_idKey {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (ik : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) ReductionDsl.IdKey ik := by
  show Fits w (BitCodec.encode ik).length
  rw [encode_idKey_length]
  exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (x : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) BV256 x := by
  show Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]; exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_bv128 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (x : BitVec 128) :
    ValFitsW w (aEnc ℓ Pt) BV128 x := by
  show Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]; exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_u64 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (x : BitVec 64) :
    ValFitsW w (aEnc ℓ Pt) U64 x := by
  show Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]; exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_u32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (x : BitVec 32) :
    ValFitsW w (aEnc ℓ Pt) U32 x := by
  show Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]; exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_u8 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (x : BitVec 8) :
    ValFitsW w (aEnc ℓ Pt) U8 x := by
  show Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]; exact fits_of_lt_2p64 hw64 (by decide)

theorem valFitsW_derivedMsgKeys {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (mk : (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)).denote) :
    ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk :=
  ⟨⟨valFitsW_bv256 hw64 mk.1.1, valFitsW_bv128 hw64 mk.1.2⟩, valFitsW_bv256 hw64 mk.2⟩

theorem valFitsW_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (m : Plain ℓ) :
    ValFitsW w (aEnc ℓ Pt) PlainT m := by
  show Fits w (BitCodec.encode m).length
  rw [encode_vec8_length]
  exact fits_of_lt_2p64 hw64 (by omega)

/-! ## 5. Concrete `SiteD` for `SlotG` & `SessOK` branch helpers -/

/-- Exact `SiteD` matching `(slotE, slotEC)` on `slotPadI`, so `exactX ≤ dynX` via `le_rfl`. -/
@[expose] def slotSiteD (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    SiteD (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) where
  f := (slotE ℓ Pt C encT w).opX
  s := (slotEC ℓ Pt C encT w hw0 n).sampX
  q := (slotEC ℓ Pt C encT w hw0 n).queryX

theorem exactX_eq_dynX_direct {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      exactX A E EC cm ρ = dynX A ⟨E.opX, EC.sampX, EC.queryX⟩ cm ρ
  | _, _, .ret e, ρ =>
    Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E e ρ
  | _, _, .bind c k, ρ => by
    simp only [exactX, dynX, exactX_eq_dynX_direct A E EC c ρ,
      fun x => exactX_eq_dynX_direct A E EC k (.cons x ρ)]
  | _, _, .ite b c d, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E b ρ,
      exactX_eq_dynX_direct A E EC c ρ, exactX_eq_dynX_direct A E EC d ρ]
  | _, _, .caseOpt e n s, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E e ρ]
    cases e.eval ρ with
    | none => exact congrArg _ (exactX_eq_dynX_direct A E EC n ρ)
    | some v => exact congrArg _ (exactX_eq_dynX_direct A E EC s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E e ρ]
    cases e.eval ρ with
    | inl v => exact congrArg _ (exactX_eq_dynX_direct A E EC l (.cons v ρ))
    | inr v => exact congrArg _ (exactX_eq_dynX_direct A E EC r (.cons v ρ))
  | _, _, .sample s e, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E e ρ]
  | _, _, .query g e, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E e ρ]
  | _, _, .iter n e body, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E e ρ,
      fun a => exactX_eq_dynX_direct A E EC body (.cons a ρ)]
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E l ρ,
      fun x => exactX_eq_dynX_direct A E EC p (.cons x ρ)]
  | _, _, .consumeFirstM K l p mk, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E l ρ,
      fun x => Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E mk (.cons x ρ),
      fun x => exactX_eq_dynX_direct A E EC p (.cons x ρ)]
  | _, _, .foldM K l z f, ρ => by
    simp only [exactX, dynX,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E l ρ,
      Computational.Proofs.WordRAM.Compile.CompXBExact.exprExtra_eq_exprWork E z ρ,
      fun x acc => exactX_eq_dynX_direct A E EC f (.cons x (.cons acc ρ))]

theorem exactX_le_dynX_slot {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t) (ρ : Env Γ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n) cm ρ ≤
      dynX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) cm ρ :=
  le_of_eq (exactX_eq_dynX_direct _ _ _ cm ρ)

/-- Lift helper shortcut: `slotLiftC` applies `Comp.inlR ∘ liftC ∘ reSampC`. -/
@[expose] def slotLiftC {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ _ (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
    (reSampC (fsSampFn ℓ Pt w hw0) cm))

/-- Lift helper shortcut for expressions: `slotLiftE` applies `Comp.inlR ∘ liftE`. -/
@[expose] def slotLiftE {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ _ (liftE (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) e)

theorem inlR_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I' : Iface S T) (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S T) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      (Comp.inlR I' Rt c).renameM ξ = Comp.inlR I' Rt (c.renameM ξ)
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind c k => by
    simp only [Comp.inlR, Comp.renameM, inlR_renameM I' Rt ξ c, inlR_renameM I' Rt (liftRen ξ) k]
  | _, _, _, ξ, .ite b c d => by
    simp only [Comp.inlR, Comp.renameM, inlR_renameM I' Rt ξ c, inlR_renameM I' Rt ξ d]
  | _, _, _, ξ, .caseOpt e n s => by
    simp only [Comp.inlR, Comp.renameM, inlR_renameM I' Rt ξ n, inlR_renameM I' Rt (liftRen ξ) s]
  | _, _, _, ξ, .caseSum e l r => by
    simp only [Comp.inlR, Comp.renameM, inlR_renameM I' Rt (liftRen ξ) l,
      inlR_renameM I' Rt (liftRen ξ) r]
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .findM _ _ b | _, _, _, ξ, .anyM _ _ b
  | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ => by
    simp only [Comp.inlR, Comp.renameM, inlR_renameM I' Rt (liftRen ξ) b]
  | _, _, _, ξ, .foldM _ _ _ f => by
    simp only [Comp.inlR, Comp.renameM, inlR_renameM I' Rt (liftRen (liftRen ξ)) f]

/-- `SessOK.ite` with distinct branch budgets via `max Bt Bf`. -/
theorem sessOK_ite_max {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Q : Env Γ → t.denote → Prop}
    {Bb Bt Bf : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc b ρ ∧ exprWork W.f b ρ ≤ Bb)
    (hc : SessOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bt)
    (hd : SessOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bf) :
    SessOK w enc A W P (.ite b c d) Q (Bb + max Bt Bf) :=
  SessOK.ite hb (hc.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left Bt Bf))
    (hd.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right Bt Bf))

/-- Vacuous `SessOK` under an unsatisfiable precondition `∀ ρ, ¬ P ρ`. -/
theorem sessOK_vac {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    (cm : Comp O I Γ t) (Q : Env Γ → t.denote → Prop) (B : ℕ)
    (habs : ∀ ρ, P ρ → False) :
    SessOK w enc A W P cm Q B where
  fits ρ hp _ := (habs ρ hp).elim
  post ρ hp _ _ _ := (habs ρ hp).elim
  dyn ρ hp _ := (habs ρ hp).elim

/-- `SessOK.caseOpt` with distinct arm budgets via `max Bn Bs`. -/
theorem sessOK_caseOpt_max {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bn Bs : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : SessOK w enc A W (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bn)
    (hs : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A W P (.caseOpt e n s) Q (Be + max Bn Bs) :=
  SessOK.caseOpt he (hn.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left Bn Bs))
    (hs.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right Bn Bs))

/-- `SessOK.caseSum` with distinct arm budgets via `max Bl Br`. -/
theorem sessOK_caseSum_max {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bl Br : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bl)
    (hr : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Br) :
    SessOK w enc A W P (.caseSum e l r) Q (Be + max Bl Br) :=
  SessOK.caseSum he (hl.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left Bl Br))
    (hr.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right Bl Br))

/-- Convenience `gsuppFiniteAll` for `fsSlotPadA`. -/
theorem slotPadA_gsuppFinite {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n) :=
  gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
    (fun g₀ => ⟨slotOtccaCod_adm g₀, fsSlotAnsCap ℓ g₀, fun _ _ h => h⟩)
    (fun _ _ _ h => h)

end Computational.Proofs.WordRAM.Session.FsSimSlotBase
