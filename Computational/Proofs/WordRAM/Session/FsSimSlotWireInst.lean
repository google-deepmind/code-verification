/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import CompXBSum appears in public runtime projection
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_slot, sessionClassesAbs appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsReSamp
public import Computational.Proofs.WordRAM.Session.FsSim1Inst  -- proof-setup: allow-public-import fsDelta appears in slotWire_step_runtime
public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import fsSlotPadA appears in public SessOKSum signature
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import SlotRespOK appears in slotWire_step_runtime
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
public import Computational.Proofs.WordRAM.Session.FsSimSlotStep  -- proof-setup: allow-public-import SaltSlotOK, SlotWireReach, and slotLiftCOpq appear in public phase signatures
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public slotQIn signature
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Mathlib.Data.Nat.Log

/-!
# Run-Local Word-RAM Simulation for `slotWireRed` (`Session/FsSimSlotWireInst`, SESS-FS-4, C6B)

**Not trusted.** Proves leaf `#33` (`SESS-FS-4`: `slotWireRed_instSimRW`), discharging the
`FsInstSimRW.slotWireRed` field of `FsSliceInst.FsSimResidual` for every hop `j < fsSlotCount (fsQ q)`
under `RAMMacros.none` and `std3` axioms via `FsIterSum.CompXBSum` / `NatCodecHolesRBSum.toRBG`
on `sampleIdealComp`'s `nBlocks ℓ` loop, plus concrete Regime A (`w = 64`, `n = 2 ^ 20`) and
Regime B (`w = 192`, `n = 2 ^ 130`) premise-satisfiability witnesses.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.AEAD.Costed (saltWireOps saltWireSig slotOtccaIface)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.Ratchet.LibsignalInst.Costed (decKE emptySaltSlotStE encKE eqADE eqCE
  eqChalSomeE eqSaltE isSlotChalSaltE isSomeE leE orE querySlotDecC querySlotEncC saltOfE
  saltSlotStTy sampleSlotIdealC sampleSlotMsgKeyC slotKeyOfC slotRedDecC slotRedEncC
  slotRedHandleC slotSaltDecC slotSaltEncC slotWireRedProg)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (SessPrimArgs SlotG advWire fsQ gameOf sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp B BV128 BV256 Comp Env Expr IdKey Iface
  OTCCATag Ops PlainT Sig Ty U64 UniformSamplerTag Var atomicFsOps atomicPureOps atomicSig bits
  derivedMsgKeysT liftRen slotAdOfV slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface toLEBytes
  wireSaltCtOfV wireSaltCtT wireSaltCtV wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length
  lawfulBitCodec_bitVec lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (bits_le_qR_add_15 slotRedHandleC_cost_le
  slotSaltDecC_cost_le slotSaltEncC_cost_le slotSwQC slotSwQueryMacro_cost_le slotSwSC
  slotSwSampMacro_cost_le swOpCU swOpMacro_cost_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsSlotWireRedAtomic
  slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compWkTop1 compilePureComp
  compilePureComp_cost_le compilePureExpr compilePureRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr
  clampedProtoSignalCodec exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  optBytesEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR TEmbed liftC liftE liftRed inlRed qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len encode_sum_inl_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK compFitsW_renameM envHd envTl
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsSlotAnsCap fsSlotCC fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsEMF0)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum NatCodecHolesRBSum RedGenOK1Sum
  compXBSum_sampleIdealBlocksC envRen sampleIdealBlocksC sampleIdealBlocksC_gsupp_len
  sampleIdealBlocksC_iterM_len slotWireRed_gen_sum_session)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn liftC_reSampC_cost
  slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compNodes_inlR compQFit_of_queriesIn
  desFin_oneStage desInit_oneStage fsCovPrimAns_simAdv fsDelta hmax_fs_fits serFin_oneStage
  serInit_oneStage slotClass_unpack)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsEMF_extOKOn_false fsSlotPadA padDomCodec
  padPairCodec)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_lHeaderExpr_ok
  slotLiftE_signalMsgEncode)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotAdBound SlotRespOK WireSaltCtBound
  desStep_slot exactX_le_dynX_slot fits_bytes_of_len fits_of_lt_2p64 fits_opFitsK_of_headroom
  fsEMF_extR7 layoutOK_of_compReq_le serStep_slot_of_respOK slotE slotEC slotEC_extRC7
  slotEC_sampX_eq slotE_opX_le slotLiftC slotLiftE slotPadA_gsuppFinite slotPadI
  slotQueryFit_dec_bound slotQueryFit_dec_sum_bound slotQueryFit_enc_bound slotSiteD
  slotToHybridHopIndex_le valFitsW_bv128 valFitsW_bv256 valFitsW_slotQenc valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (idKeyLitExpr_ok qFree_idKeyLitExpr
  qFree_pkLitExpr qFree_renameM qFree_saltOfSlotAdExpr sessOK_wkTop1 slotLiftE_letE_eq
  slotLiftE_pair slotLiftE_renameM slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (atomicFsOps_cost_pos
  compNodes_liftC_le_tightCN exprNoOp exprNodes_renameM' fsTblAdv_postLe ramWidthOK_of_mul_lt_pow
  slotPadA_hChal slotPadA_hdflt slotSwQB slotSwQueryMacro_tightCN_le slotSwSB
  slotSwSampMacro_tightCN_le srcExprN srcTightCN srcTightEN swOpB swOpMacro_tightEN_le swOpN
  swOpMacro_exprNodes_le tightCN tightCN_compilePureComp_le tightCN_reSampC tightEN tightENP)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (SaltSlotOK SlotWireReach
  chalBound_some_of_enc enc_opt_len_le_of_wireSaltCtBound env_get_succ env_get_zero
  qFree_compile_eqChalSomeE qFree_compile_eqSaltE qFree_compile_isSlotChalSaltE
  qFree_compile_saltOfE saltSlotOK_mono slotCompileC slotCompileE slotLiftCOpq
  slotLiftC_bind_eq slotLiftC_caseOpt_qFree slotLiftC_caseSum_qFree slotLiftC_compWkTop1
  slotLiftC_ite_qFree slotLiftC_querySlotEncC_ok slotLiftC_ret_eq slotLiftC_slotKeyOfC_ok
  slotLiftC_slotRedDecC_ok slotLiftC_slotSaltDecC_ok slotLiftC_slotSaltEncC_false_ok)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotAdOfV_slotAdV wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxSlot
  sessionClassesAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotWireInst

/-! ## §1. `SessOKSum` (`compFitsW` + `gsupp` Postcondition + `CompXBSum`) & Combinators -/

section SessOKSumComb

structure SessOKSum {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ}
    (hw0 : 0 < w) (n : ℕ) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop where
  fits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) cm ρ
  post : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
    ∀ y ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (wireEval cm ρ), Q ρ y
  xb : ∃ X, CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) cm X ∧
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ B

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
  (C : Crypto) (encT : Pt → PublicKey)

theorem SessOKSum.valFitsW {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOKSum hw0 n C encT P cm Q B) {ρ : Env Γ}
    (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    {y : t.denote} (hy : y ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (wireEval cm ρ)) :
    ValFitsW w (aEnc ℓ Pt) t y :=
  compFitsW_val w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) cm ρ hρ (h.fits ρ hp hρ) y hy

private theorem SessOKSum.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOKSum hw0 n C encT P cm Q B)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SessOKSum hw0 n C encT P' cm Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp) hρ
  post ρ hp hρ y hy := hQ ρ y hp (h.post ρ (hP ρ hp) hρ y hy)
  xb := by
    obtain ⟨X, hX, hle⟩ := h.xb
    exact ⟨X, hX, fun ρ hp hρ => (hle ρ (hP ρ hp) hρ).trans hB⟩

theorem sessOKSum_of_cm_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    (heq : c₁ = c₂) (h : SessOKSum hw0 n C encT P c₂ Q B) :
    SessOKSum hw0 n C encT P c₁ Q B :=
  heq ▸ h

private theorem sessOKSum_of_sessOK (hPtL : LawfulBitCodec Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P cm Q B) :
    SessOKSum hw0 n C encT P cm Q B where
  fits := h.fits
  post := h.post
  xb := ⟨_, CompXBSum.of_compXB (compXB_exactX _ _ _
      (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT) cm),
    fun ρ hp hρ => (exactX_le_dynX_slot (n := n) hw0 C encT cm ρ).trans (h.dyn ρ hp hρ)⟩

private theorem SessOKSum.vac (hPtL : LawfulBitCodec Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ)
    (habs : ∀ ρ, P ρ → False) :
    SessOKSum hw0 n C encT P cm Q B where
  fits ρ hp _ := (habs ρ hp).elim
  post ρ hp _ _ _ := (habs ρ hp).elim
  xb := ⟨_, CompXBSum.of_compXB (compXB_exactX _ _ _
      (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT) cm),
    fun ρ hp _ => (habs ρ hp).elim⟩

private theorem SessOKSum.bind (hPtL : LawfulBitCodec Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ a}
    {k : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : SessOKSum hw0 n C encT P c Qa Bc)
    (hk : SessOKSum hw0 n C encT (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SessOKSum hw0 n C encT P (.bind c k) Qb (Bc + Bk) where
  fits ρ hp hρ :=
    ⟨hc.fits ρ hp hρ, fun x hx =>
      let hvx := hc.valFitsW hw0 C encT hp hρ hx
      let hqx := hc.post ρ hp hρ x hx
      ⟨hvx, hk.fits (.cons x ρ) ⟨hp, hqx⟩ ⟨hvx, hρ⟩⟩⟩
  post ρ hp hρ y hy := by
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact hk.post (.cons x ρ) ⟨hp, hc.post ρ hp hρ x hx⟩
      ⟨hc.valFitsW hw0 C encT hp hρ hx, hρ⟩ y hyk
  xb := by
    obtain ⟨Xc, hXc, hXcb⟩ := hc.xb
    obtain ⟨Xk, hXk, hXkb⟩ := hk.xb
    have hfin : GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n) :=
      slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
    let X : Env Γ → ℕ := fun ρ =>
      Xc ρ + sSup ((fun x => Xk (.cons x ρ)) ''
        gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n) (wireEval c ρ))
    refine ⟨X, .bind c k Xc Xk X hXc hXk (fun ρ =>
      ⟨Nat.le_add_right _ _, fun x hx =>
        Nat.add_le_add_left
          (le_csSup (((hfin _).image (fun x => Xk (.cons x ρ))).bddAbove) ⟨x, hx, rfl⟩) _⟩),
      fun ρ hp hρ => ?_⟩
    refine Nat.add_le_add (hXcb ρ hp hρ) ?_
    by_cases hne : (gsupp (slotPadI ℓ Pt C encT w hw0)
        (fsSlotPadA ℓ Pt C encT w hw0 n) (wireEval c ρ)).Nonempty
    · exact csSup_le (hne.image _) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hXkb (.cons x ρ) ⟨hp, hc.post ρ hp hρ x hx⟩
          ⟨hc.valFitsW hw0 C encT hp hρ hx, hρ⟩)
    · have hemp : gsupp (slotPadI ℓ Pt C encT w hw0)
          (fsSlotPadA ℓ Pt C encT w hw0 n) (wireEval c ρ) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]

private theorem SessOKSum.ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool}
    {c d : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bt Bf : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) b ρ ∧ exprWork (slotE ℓ Pt C encT w).opX b ρ ≤ Bb)
    (hc : SessOKSum hw0 n C encT (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bt)
    (hd : SessOKSum hw0 n C encT (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bf) :
    SessOKSum hw0 n C encT P (.ite b c d) Q (Bb + max Bt Bf) where
  fits ρ hp hρ := by
    refine ⟨(hb ρ hp hρ).1, ?_⟩
    cases hx : b.eval ρ
    · exact hd.fits ρ ⟨hp, hx⟩ hρ
    · exact hc.fits ρ ⟨hp, hx⟩ hρ
  post ρ hp hρ y hy := by
    dsimp only [wireEval] at hy
    cases hx : b.eval ρ
    · rw [hx] at hy; exact hd.post ρ ⟨hp, hx⟩ hρ y hy
    · rw [hx] at hy; exact hc.post ρ ⟨hp, hx⟩ hρ y hy
  xb := by
    obtain ⟨Xc, hXc, hXcb⟩ := hc.xb
    obtain ⟨Xd, hXd, hXdb⟩ := hd.xb
    refine ⟨fun ρ => exprExtra (slotE ℓ Pt C encT w) b ρ + (if b.eval ρ then Xc ρ else Xd ρ),
      .ite b c d Xc Xd _ hXc hXd (fun _ => le_rfl), fun ρ hp hρ => ?_⟩
    dsimp only
    rw [exprExtra_eq_exprWork (slotE ℓ Pt C encT w) b ρ]
    have hbw := (hb ρ hp hρ).2
    cases hx : b.eval ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hd' := hXdb ρ ⟨hp, hx⟩ hρ; omega
    · simp only [↓reduceIte]
      have hc' := hXcb ρ ⟨hp, hx⟩ hρ; omega

private theorem SessOKSum.caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b)}
    {l : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (a :: Γ) t}
    {r : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bl Br : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork (slotE ℓ Pt C encT w).opX e ρ ≤ Be ∧
        (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : SessOKSum hw0 n C encT (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bl)
    (hr : SessOKSum hw0 n C encT (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Br) :
    SessOKSum hw0 n C encT P (.caseSum e l r) Q (Be + max Bl Br) where
  fits ρ hp hρ := by
    obtain ⟨hef, _, hQa, hQb⟩ := he ρ hp hρ
    have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
    refine ⟨hef, ?_⟩
    cases hx : e.eval ρ with
    | inl va =>
      rw [hx] at hev
      exact hl.fits (.cons va ρ) ⟨hp, hQa va hx⟩ ⟨hev, hρ⟩
    | inr vb =>
      rw [hx] at hev
      exact hr.fits (.cons vb ρ) ⟨hp, hQb vb hx⟩ ⟨hev, hρ⟩
  post ρ hp hρ z hz := by
    obtain ⟨hef, _, hQa, hQb⟩ := he ρ hp hρ
    have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
    dsimp only [wireEval] at hz
    cases hx : e.eval ρ with
    | inl va =>
      rw [hx] at hz hev
      exact hl.post (.cons va ρ) ⟨hp, hQa va hx⟩ ⟨hev, hρ⟩ z hz
    | inr vb =>
      rw [hx] at hz hev
      exact hr.post (.cons vb ρ) ⟨hp, hQb vb hx⟩ ⟨hev, hρ⟩ z hz
  xb := by
    obtain ⟨Xl, hXl, hXlb⟩ := hl.xb
    obtain ⟨Xr, hXr, hXrb⟩ := hr.xb
    refine ⟨fun ρ => exprExtra (slotE ℓ Pt C encT w) e ρ +
        Sum.elim (fun va => Xl (.cons va ρ)) (fun vb => Xr (.cons vb ρ)) (e.eval ρ),
      .caseSum e l r Xl Xr _ hXl hXr (fun _ => le_rfl), fun ρ hp hρ => ?_⟩
    obtain ⟨hef, hew, hQa, hQb⟩ := he ρ hp hρ
    have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
    dsimp only
    rw [exprExtra_eq_exprWork (slotE ℓ Pt C encT w) e ρ]
    cases hx : e.eval ρ with
    | inl va =>
      rw [hx] at hev
      have hl' := hXlb (.cons va ρ) ⟨hp, hQa va hx⟩ ⟨hev, hρ⟩
      dsimp only [Sum.elim]; omega
    | inr vb =>
      rw [hx] at hev
      have hr' := hXrb (.cons vb ρ) ⟨hp, hQb vb hx⟩ ⟨hev, hρ⟩
      dsimp only [Sum.elim]; omega

private theorem SessOKSum.wkTop1 {Γ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (atomicSig ℓ Pt)} {P : a.denote → Prop}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) [a] t}
    {Q : a.denote → t.denote → Prop} {B : ℕ}
    (h : SessOKSum hw0 n C encT (fun ρ => P (envHd ρ)) cm (fun ρ y => Q (envHd ρ) y) B) :
    SessOKSum hw0 n C encT (fun ρ' : Env (a :: Γ) => P (envHd ρ'))
      (cm.renameM (wkTop1Ren (Γ := Γ) (a := a)))
      (fun ρ' y => Q (envHd ρ') y) B where
  fits ρ' hp' hρ' := by
    cases ρ' with
    | cons x _ =>
      exact (compFitsW_renameM w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) cm
        (wkTop1Ren (Γ := Γ) (a := a)) (.cons x .nil) (.cons x _)
        (fun _ v => by cases v with | zero => rfl | succ u => exact nomatch u)).mpr
        (h.fits (.cons x .nil) hp' ⟨hρ'.1, trivial⟩)
  post ρ' hp' hρ' y hy := by
    cases ρ' with
    | cons x _ =>
      rw [wireEval_renameM cm (wkTop1Ren (Γ := Γ) (a := a)) (.cons x .nil) (.cons x _)
        (fun _ v => by cases v with | zero => rfl | succ u => exact nomatch u)] at hy
      exact h.post (.cons x .nil) hp' ⟨hρ'.1, trivial⟩ y hy
  xb := by
    obtain ⟨X, hX, hle⟩ := h.xb
    refine ⟨fun ρ' => X (envRen (wkTop1Ren (Γ := Γ) (a := a)) ρ'),
      hX.renameM (wkTop1Ren (Γ := Γ) (a := a)), fun ρ' hp' hρ' => ?_⟩
    cases ρ' with
    | cons x _ => exact hle (.cons x .nil) hp' ⟨hρ'.1, trivial⟩

end SessOKSumComb

/-! ## §2. `sampleIdealComp` & `slotSaltEncC true qR` (`SessOKSum`) -/

section IdealAndEncTrue

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtL : LawfulBitCodec Pt)
  (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

include hWin hPtLe hPtEq hℓ hW in
private theorem slotLiftC_sampleIdealComp_okSum :
    SessOKSum hw0 n C encT
      (fun ρ : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] => SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ))
      (slotLiftC hw0 C encT (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
      (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (1210000 * ℓ + 2 ^ 30) := by
  let K := Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n
  have hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k :=
    ⟨ptBitsOf Pt, hPtLe, hPtEq⟩
  have hOK := K.liftC_sampleIdealComp_ok hWin hPtF hℓ hW
  obtain ⟨X, hX, hle⟩ := K.compXBSum_sampleIdealComp hWin hPtF hℓ hW
  exact ⟨hOK.fits, hOK.post, ⟨X, hX, fun ρ hp hρ => hle ρ hp hρ⟩⟩

include hWin hPtL hPtLe hPtEq hℓ hW in
/-- `slotSaltEncC true qR` (`slotWireRed` right side: samples ideal ciphertext via `sampleSlotIdealC`). -/
private theorem slotLiftC_slotSaltEncC_true_okSum (qR bound : ℕ)
    (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOKSum hw0 n C encT
      (fun ρ : Env (FsSimSlotStep.saltSlotStAT ℓ Pt :: .prod slotAdT PlainT ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ))))
      (fun _ y =>
        SaltSlotOK (bound + 1) y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (qR * 2 ^ 16 + 1300000 * ℓ + 2 ^ 31) := by
  let Γ_sw := saltSlotStTy (Pt := Pt) ℓ ::
    .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ
  let Γ₀ := FsSimSlotStep.saltSlotStAT ℓ Pt :: .prod slotAdT PlainT ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let Γ₁ := BV256 :: Γ₀
  let Γ₂ := .prod derivedMsgKeysT (FsSimSlotStep.saltSlotStAT ℓ Pt) :: Γ₁
  let ctExpr : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSaltCtT :=
    .letE (.pair (.fst (.var .zero))
      (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ (.succ .zero)))))))
      (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
  let idealBr : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ₂
      (.prod (.opt wireSaltCtT) (FsSimSlotStep.saltSlotStAT ℓ Pt)) :=
    .bind (slotCompileC C ℓ encT idOf
        (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1
          (Γ := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw)
          (.fst (.var (.succ (.succ (.succ .zero)))))))
      (.ret (.pair (.some (.var .zero))
        (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
          (.snd (.snd (.var (.succ .zero)))))))
  have hscEnc : slotCompileC C ℓ encT idOf
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ)) =
    .ite (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
      (.ret (.pair .none (.var .zero)))
      (.bind (.ret (slotCompileE C ℓ encT idOf
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.fst (.var (.succ .zero))))))
        (.bind (slotCompileC C ℓ encT idOf
            (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
              (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)))
          (.ite (.bool true) idealBr
            (.ret (.pair (.some ctExpr)
              (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr))
                (.snd (.snd (.var .zero))))))))) := rfl
  refine sessOKSum_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscEnc).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  let QOut : Env Γ₀ →
      (Ty.prod (.opt wireSaltCtT) (FsSimSlotStep.saltSlotStAT ℓ Pt)).denote → Prop :=
    fun _ y => SaltSlotOK (bound + 1) y.2 ∧
      (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc
  have hThen : SessOKSum hw0 n C encT
      (fun ρ : Env Γ₀ =>
        (SaltSlotOK bound (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1) ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.fst (.var .zero)) (.bool false) (.bool true)).eval ρ = true)
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero)))) QOut 0 :=
    sessOKSum_of_sessOK hw0 C encT hPtL
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by
          simp only [QOut, Expr.eval, env_get_zero]
          exact ⟨saltSlotOK_mono (Nat.le_succ _) hp.1.1,
            enc_opt_len_le_of_wireSaltCtBound none (fun _ h => by cases h)⟩)
        (fun _ _ _ => le_refl 0))
  have hSalt : SessOKSum hw0 n C encT
      (fun ρ : Env Γ₀ =>
        (SaltSlotOK bound (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1) ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.fst (.var .zero)) (.bool false) (.bool true)).eval ρ = false)
      (slotLiftC hw0 C encT (.ret (slotCompileE C ℓ encT idOf
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.fst (.var (.succ .zero)))))))
      (fun _ _ => True) 0 :=
    sessOKSum_of_sessOK hw0 C encT hPtL
      (slotLiftE_ret_of_qFree hw0 C encT (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
  have hKey := sessOKSum_of_sessOK hw0 C encT hPtL
    ((slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 hℓ hW C encT idOf
      qR bound hqR hbound
      (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)).conseq
      (P' := fun ρ' : Env Γ₁ =>
        ((SaltSlotOK bound (envHd (envTl ρ')) ∧
            SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ'))).1) ∧
          (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
            (.fst (.var .zero)) (.bool false) (.bool true)).eval (envTl ρ') = false) ∧
        True)
      (fun _ h => h.1.1.1) (fun _ _ _ h => h) le_rfl)
  let P2 : Env Γ₂ → Prop := fun ρ'' =>
    (((SaltSlotOK bound (envHd (envTl (envTl ρ''))) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl (envTl ρ'')))).1) ∧
      (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
        (.fst (.var .zero)) (.bool false) (.bool true)).eval (envTl (envTl ρ'')) = false) ∧
      True) ∧
    ((envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1 ∧ (envHd ρ'').2.2.length ≤ bound + 1)
  let PT2 : Env Γ₂ → Prop := fun ρ'' =>
    P2 ρ'' ∧ (Expr.bool (O := atomicFsOps ℓ Pt C encT) true).eval ρ'' = true
  have hIdealSampEq :
      slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1
          (Γ := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw)
          (.fst (.var (.succ (.succ (.succ .zero))))))) =
      .bind
        (slotLiftC hw0 C encT (.ret (.fst (.var (.succ (.succ (.succ .zero)))))))
        ((slotLiftC hw0 C encT (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
            (UniformSamplerTag.base b) .unit))).renameM (wkTop1Ren (Γ := Γ₂) (a := slotAdT))) :=
    congrArg (Comp.bind (slotLiftC hw0 C encT (.ret (.fst (.var (.succ (.succ (.succ .zero))))))))
      (slotLiftC_compWkTop1 hw0 C encT
        (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
            (UniformSamplerTag.base b) .unit)))
  have hIdealSamp : SessOKSum (t := wireSaltCtT) hw0 n C encT PT2
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1
          (Γ := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw)
          (.fst (.var (.succ (.succ (.succ .zero))))))))
      (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (0 + (1210000 * ℓ + 2 ^ 30)) := by
    refine sessOKSum_of_cm_eq hw0 C encT hIdealSampEq ?_
    have hArg : SessOKSum hw0 n C encT PT2
        (slotLiftC hw0 C encT (.ret (.fst (.var (.succ (.succ (.succ .zero)))))))
        (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a) 0 :=
      sessOKSum_of_sessOK hw0 C encT hPtL
        (slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
          (fun ρ'' hp _ => by
            simp only [Expr.eval, env_get_succ, env_get_zero]
            exact hp.1.1.1.1.2)
          (fun _ _ _ => le_refl 0))
    have hSmp := (SessOKSum.wkTop1 hw0 C encT (Γ := Γ₂)
      (a := slotAdT) (t := wireSaltCtT)
      (P := SlotAdBound (sessSendMaxSlot ℓ))
      (Q := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (slotLiftC_sampleIdealComp_okSum (n := n) hWin hw0 hPtLe hPtEq hℓ hW C encT)).conseq
      hw0 C encT
      (P' := fun ρ''' : Env (slotAdT :: Γ₂) =>
        PT2 (envTl ρ''') ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ'''))
      (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl
    exact SessOKSum.bind hw0 C encT hPtL hArg hSmp
  have hIdealRet : SessOKSum hw0 n C encT
      (fun ρ''' : Env (wireSaltCtT :: Γ₂) =>
        PT2 (envTl ρ''') ∧ WireSaltCtBound (24 * ℓ + 2 ^ 16) (envHd ρ'''))
      (slotLiftC hw0 C encT (.ret (.pair (.some (.var .zero))
        (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
          (.snd (.snd (.var (.succ .zero))))))))
      (fun ρ''' y => QOut (envTl (envTl (envTl ρ'''))) y) 0 :=
    sessOKSum_of_sessOK hw0 C encT hPtL
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩)
        (fun ρ''' hp _ => by
          simp only [QOut, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨⟨chalBound_some_of_enc hp.1.1.1.1.1.2 hp.2, hp.1.1.2.2⟩, ?_⟩
          exact enc_opt_len_le_of_wireSaltCtBound (some (envHd ρ'''))
            (fun ct hct => Option.some.inj hct ▸ hp.2))
        (fun _ _ _ => le_refl 0))
  have hTrue2 : SessOKSum hw0 n C encT PT2 (slotLiftC hw0 C encT idealBr)
      (fun ρ'' y => QOut (envTl (envTl ρ'')) y)
      ((0 + (1210000 * ℓ + 2 ^ 30)) + 0) :=
    sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
      (SessOKSum.bind hw0 C encT hPtL hIdealSamp hIdealRet)
  have hIte2 : SessOKSum hw0 n C encT P2
      (slotLiftC hw0 C encT (.ite (.bool true) idealBr
        (.ret (.pair (.some ctExpr)
          (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr))
            (.snd (.snd (.var .zero))))))))
      (fun ρ'' y => QOut (envTl (envTl ρ'')) y)
      (0 + max ((0 + (1210000 * ℓ + 2 ^ 30)) + 0) 0) :=
    sessOKSum_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
      (SessOKSum.ite hw0 C encT (Bb := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
        hTrue2 (SessOKSum.vac hw0 C encT hPtL _ _ 0 fun _ h => Bool.noConfusion h.2))
  have hElse := sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
    (SessOKSum.bind hw0 C encT hPtL (Qa := fun _ _ => True) (Qb := QOut) hSalt
      (sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOKSum.bind hw0 C encT hPtL (Qb := fun ρ' y => QOut (envTl ρ') y) hKey hIte2)))
  exact (SessOKSum.ite hw0 C encT
    (b := .caseOpt (.fst (.var .zero)) (.bool false) (.bool true)) (Bb := 0)
    (fun ρ _ _ => by
      simp only [exprFitsW, exprWork, Expr.eval, env_get_zero]
      cases (envHd ρ).1 <;> exact ⟨⟨trivial, trivial⟩, le_refl 0⟩)
    hThen hElse).conseq hw0 C encT (fun _ h => h) (fun _ _ _ h => h) (by omega)

end IdealAndEncTrue

/-! ## §3. `slotRedEncC_okSum` & `slotWireRed_handle_okSum_at` -/

section SlotWireHandleSum

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtL : LawfulBitCodec Pt)
  (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

include hWin hPtL hℓ in
private theorem slotLiftC_slotRedEncC_okSum
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    {BL BR : ℕ} {Γ : List (Ty (saltWireSig Pt ℓ))}
    (hEncL : SessOKSum (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      hw0 n C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvL0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvL1 y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc) BL)
    (hEncR : SessOKSum (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      hw0 n C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvR0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvR1 y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc) BR) :
    SessOKSum (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      hw0 n C encT
      (fun ρ : Env (.prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ))))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧
        ∃ o, y.1 = .inl o ∧ (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (max (10000 * ℓ + 2 ^ 30) (max BR BL)) := by
  let tOut : Ty (atomicSig ℓ Pt) := .prod (slotOtccaCodec ℓ Pt).R
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let Γ_e := .prod slotAdT PlainT ::
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let Qe : Env Γ_e → tOut.denote → Prop := fun _ y =>
    (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧
    ∃ o, y.1 = .inl o ∧ (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc
  have hscEnc : slotCompileC C ℓ encT idOf
      (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ)) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero))))))))))) := rfl
  refine sessOKSum_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscEnc).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  have hk1Fit : Fits w (k + 1) := fits_of_lt_2p64 hWin.1 (by omega)
  have hkFit : Fits w k := fits_of_lt_2p64 hWin.1 (by omega)
  have h1Fit : Fits w 1 := fits_of_lt_2p64 hWin.1 (by decide)
  let PExt : Env Γ_e → Prop := fun ρ =>
    ((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
      SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
      (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ) ∧
    (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = true
  have hExt : SessOKSum hw0 n C encT PExt
      (slotLiftC hw0 C encT (.bind
        (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))))
      Qe (10000 * ℓ + 2 ^ 30) := by
    refine sessOKSum_of_sessOK hw0 C encT hPtL
      (FsSimSlotStep.sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_)
    have hq := slotLiftC_querySlotEncC_ok (n := n) (P := PExt) hWin hw0 hℓ C encT
      (x := .var .zero) rfl (fun ρ hp _ =>
        ⟨trivial, rfl, by simp only [Expr.eval, env_get_zero]; exact hp.1.2.2.2⟩)
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.opt wireSaltCtT :: Γ_e) =>
          PExt (envTl ρ') ∧
          (BitCodec.encode ((envHd ρ').map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
        (slotLiftC hw0 C encT (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))
        (fun ρ' y => Qe (envTl ρ') y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' hp _ => by
          simp only [Qe, Expr.eval, env_get_succ, env_get_zero]
          exact ⟨fun i => hML _ (hp.1.1.1 i), fun i => hMR _ (hp.1.1.2.1 i),
            envHd ρ', rfl, hp.2⟩)
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qe) hq hret).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PRight : Env Γ_e → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = true
  have hRight : SessOKSum hw0 n C encT PRight
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inl (.fst (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
      Qe BR := by
    refine sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOKSum hw0 n C encT PRight
        (slotLiftC hw0 C encT (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvR0 s) 0 :=
      sessOKSum_of_sessOK hw0 C encT hPtL
        (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ hp _ => by
            simp only [Expr.eval, env_get_succ, env_get_zero]
            exact hp.1.1.2.1 (envHd ρ).1.1)
          (fun _ _ _ => le_refl 0))
    have hMidR := hEncR.conseq hw0 C encT
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_e) =>
        PRight (envTl ρ') ∧ InvR0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOKSum hw0 n C encT
        (fun ρ'' : Env (.prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_e) =>
          (PRight (envTl (envTl ρ'')) ∧ InvR0 (envHd (envTl ρ''))) ∧
          (InvR1 (envHd ρ'').2 ∧
            (BitCodec.encode ((envHd ρ'').1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc))
        (slotLiftC hw0 C encT (.ret (.pair (.inl (.fst (.var .zero)))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
        (fun ρ'' y => Qe (envTl (envTl ρ'')) y) 0 :=
      sessOKSum_of_sessOK hw0 C encT hPtL
        (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩⟩⟩)
          (fun ρ'' hp _ => by
            simp only [Qe, Expr.eval, env_get_succ, env_get_zero]
            refine ⟨fun i => hML _ (hp.1.1.1.1.1 i), fun i => ?_, (envHd ρ'').1, rfl, hp.2.2⟩
            change InvR1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
              else (envHd (envTl (envTl (envTl ρ'')))).2 i)
            split_ifs
            · exact hp.2.1
            · exact hMR _ (hp.1.1.1.1.2.1 i))
          (fun _ _ _ => le_refl 0))
    exact (SessOKSum.bind hw0 C encT hPtL (Qb := Qe) hget
      (sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOKSum.bind hw0 C encT hPtL (Qb := fun ρ' y => Qe (envTl ρ') y) hMidR hret))).conseq
      hw0 C encT (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PLeft : Env Γ_e → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = false
  have hLeft : SessOKSum hw0 n C encT PLeft
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inl (.fst (.var .zero)))
            (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      Qe BL := by
    refine sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOKSum hw0 n C encT PLeft
        (slotLiftC hw0 C encT (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvL0 s) 0 :=
      sessOKSum_of_sessOK hw0 C encT hPtL
        (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ hp _ => by
            simp only [Expr.eval, env_get_succ, env_get_zero]
            exact hp.1.1.1 (envHd ρ).1.1)
          (fun _ _ _ => le_refl 0))
    have hMidL := hEncL.conseq hw0 C encT
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_e) =>
        PLeft (envTl ρ') ∧ InvL0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOKSum hw0 n C encT
        (fun ρ'' : Env (.prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_e) =>
          (PLeft (envTl (envTl ρ'')) ∧ InvL0 (envHd (envTl ρ''))) ∧
          (InvL1 (envHd ρ'').2 ∧
            (BitCodec.encode ((envHd ρ'').1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc))
        (slotLiftC hw0 C encT (.ret (.pair (.inl (.fst (.var .zero)))
          (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.snd (.var (.succ (.succ (.succ .zero)))))))))
        (fun ρ'' y => Qe (envTl (envTl ρ'')) y) 0 :=
      sessOKSum_of_sessOK hw0 C encT hPtL
        (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
          (fun ρ'' hp _ => by
            simp only [Qe, Expr.eval, env_get_succ, env_get_zero]
            refine ⟨fun i => ?_, fun i => hMR _ (hp.1.1.1.1.2.1 i), (envHd ρ'').1, rfl, hp.2.2⟩
            change InvL1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
              else (envHd (envTl (envTl (envTl ρ'')))).1 i)
            split_ifs
            · exact hp.2.1
            · exact hML _ (hp.1.1.1.1.1 i))
          (fun _ _ _ => le_refl 0))
    exact (SessOKSum.bind hw0 C encT hPtL (Qb := Qe) hget
      (sessOKSum_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOKSum.bind hw0 C encT hPtL (Qb := fun ρ' y => Qe (envTl ρ') y) hMidL hret))).conseq
      hw0 C encT (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hInner := sessOKSum_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
    (SessOKSum.ite hw0 C encT
      (b := .and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
        (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
      (Bb := 0)
      (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨⟨trivial, h1Fit⟩, ⟨hkFit, trivial⟩⟩,
        le_refl 0⟩) hRight hLeft)
  exact (SessOKSum.ite hw0 C encT
    (b := .eqN (.fst (.fst (.var .zero))) (.nat (k + 1))) (Bb := 0)
    (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨trivial, hk1Fit⟩, le_refl 0⟩)
    hExt hInner).conseq hw0 C encT (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotWireHandlePre {Pt : Type} [BitCodec Pt] (ℓ n bound : ℕ)
    (ρ : Env [Ty.prod (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt))
        (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt)),
      (slotOtccaCodec ℓ Pt).Q]) : Prop :=
  (∀ i, SaltSlotOK bound ((envHd ρ).1 i)) ∧
  (∀ i, SaltSlotOK bound ((envHd ρ).2 i)) ∧
  ∃ t : (SlotG Pt ℓ).Domain, slotQueryFit ℓ n t ∧ envHd (envTl ρ) = (slotOtccaCodec ℓ Pt).qenc t

@[expose] def slotWireHandlePost {Pt : Type} [BitCodec Pt] (ℓ n bound : ℕ)
    (ρ : Env [Ty.prod (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt))
        (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt)),
      (slotOtccaCodec ℓ Pt).Q])
    (y : (Ty.prod (slotOtccaCodec ℓ Pt).R
      (.prod (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt))
        (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt)))).denote) : Prop :=
  (∀ i, SaltSlotOK (bound + 1) (y.2.1 i)) ∧
  (∀ i, SaltSlotOK (bound + 1) (y.2.2 i)) ∧
  ∀ t : (SlotG Pt ℓ).Domain, slotQueryFit ℓ n t →
    envHd (envTl ρ) = (slotOtccaCodec ℓ Pt).qenc t → SlotRespOK ℓ t y.1

private theorem slotWireRed_budget_le_fsOtherXMax (ℓ n q : ℕ) :
    max (max (10000 * ℓ + 2 ^ 30)
        (max (fsQ q * 2 ^ 16 + 1300000 * ℓ + 2 ^ 31)
             (fsQ q * 2 ^ 16 + 40000 * ℓ + 2 ^ 29)))
      (max (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20)
        (max (340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
             (340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28))) ≤
      fsOtherXMax ℓ n q - 2 ^ 20 := by
  unfold sessQueryMaxSlot fsOtherXMax
  omega

include hWin hPtL hPtLe hPtEq hℓ hW in
theorem slotWireRed_handle_okSum_at (k bound : ℕ)
    (hk : k + 1 < 2 ^ 32) (hqR : fsQ q < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32) :
    SessOKSum hw0 n C encT
      (slotWireHandlePre ℓ n bound)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true (fsQ q) (Γ := Γ)))))
      (slotWireHandlePost ℓ n bound)
      (fsOtherXMax ℓ n q - 2 ^ 20) := by
  let slTy := saltSlotStTy (Pt := Pt) ℓ
  let srTy := saltSlotStTy (Pt := Pt) ℓ
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let Γ_tail : List (Ty (atomicSig ℓ Pt)) :=
    .prod (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt)) (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ_q
  let hUnfold :
      slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true (fsQ q) (Γ := Γ)))) =
      .caseSum (.var (.succ .zero))
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true (fsQ q) (Γ := Γ))
            (Γ := Γ_q))))
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true (fsQ q) (Γ := Γ))
            (Γ := Γ_q)))) := by
    dsimp only [slotLiftCOpq]
    have hscH : slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true (fsQ q) (Γ := Γ))) =
      .caseSum (.var (.succ .zero))
        (slotCompileC C ℓ encT idOf
          (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true (fsQ q) (Γ := Γ))
            (Γ := Γ_q)))
        (slotCompileC C ℓ encT idOf
          (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true (fsQ q) (Γ := Γ))
            (Γ := Γ_q))) := rfl
    exact (congrArg (slotLiftC hw0 C encT) hscH).trans
      (slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl)
  refine sessOKSum_of_cm_eq hw0 C encT hUnfold ?_
  have hEncL := sessOKSum_of_sessOK hw0 C encT hPtL
    ((slotLiftC_slotSaltEncC_false_ok (Pt := Pt) (ℓ := ℓ) (n := n)
      hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (fsQ q) bound hqR hbound
      (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)).conseq
      (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (FsSimSlotStep.saltSlotStAT ℓ Pt)).denote) =>
        SaltSlotOK (bound + 1) y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (fun _ h => h)
      (fun _ (y : (Ty.prod (.opt wireSaltCtT) (FsSimSlotStep.saltSlotStAT ℓ Pt)).denote) _ hy =>
        ⟨hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩)
      le_rfl)
  have hEncR := slotLiftC_slotSaltEncC_true_okSum (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtL hPtLe hPtEq hℓ hW C encT idOf (fsQ q) bound hqR hbound
    (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)
  have hDecL := slotLiftC_slotSaltDecC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf true false (fsQ q) bound hqR hbound
    (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)
  have hDecR := slotLiftC_slotSaltDecC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf false true (fsQ q) bound hqR hbound
    (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)
  let Qa : Env Γ_tail → (slotAdT.prod PlainT).denote → Prop := fun ρ x =>
    envHd (envTl ρ) = .inl x ∧
    SlotAdBound (sessSendMaxSlot ℓ) x.1 ∧
    (BitCodec.encode (slotAdOfV x.1, x.2)).length ≤ sessSendMaxSlot ℓ
  let Qb : Env Γ_tail → (slotAdT.prod wireSaltCtT).denote → Prop := fun ρ d =>
    envHd (envTl ρ) = .inr d ∧
    SlotAdBound (sessQueryMaxSlot ℓ n) d.1 ∧
    WireSaltCtBound (sessQueryMaxSlot ℓ n) d.2 ∧
    (BitCodec.encode (slotAdOfV d.1, wireSaltCtOfV d.2)).length ≤ sessQueryMaxSlot ℓ n
  have hEncArm := (slotLiftC_slotRedEncC_okSum (slTy := slTy) (srTy := srTy)
    hWin hw0 hPtL hℓ C encT idOf k hk
    (SaltSlotOK bound) (SaltSlotOK (bound + 1))
    (SaltSlotOK bound) (SaltSlotOK (bound + 1))
    (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
    (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
    (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false (fsQ q) (Γ := Γ))
    (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true (fsQ q) (Γ := Γ))
    (Γ := Γ_q) hEncL hEncR).conseq hw0 C encT
    (P' := fun ρ' : Env (slotAdT.prod PlainT :: Γ_tail) =>
      slotWireHandlePre ℓ n bound (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
    (Q' := fun ρ' y => slotWireHandlePost ℓ n bound (envTl ρ') y)
    (fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.2.2.1, hp.2.2.2⟩)
    (fun ρ' y hp hy => by
      rcases hy with ⟨hL, hR, o, ho, hcap⟩
      refine ⟨hL, hR, fun t _ hqenc => ?_⟩
      have hq' := hp.2.1.symm.trans hqenc
      cases t with
      | inl _ => rw [ho]; exact hcap
      | inr t0 =>
        have hbad : (Sum.inl (envHd ρ') :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) =
            Sum.inr (slotAdV t0.1, wireSaltCtV t0.2) := hq'
        cases hbad)
    le_rfl
  have hDecArm := (sessOKSum_of_sessOK hw0 C encT hPtL
    (slotLiftC_slotRedDecC_ok (slTy := slTy) (srTy := srTy)
      hWin hw0 hℓ C encT idOf k hk
      (SaltSlotOK bound) (SaltSlotOK (bound + 1))
      (SaltSlotOK bound) (SaltSlotOK (bound + 1))
      (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
      (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true (fsQ q) (Γ := Γ))
      (Γ := Γ_q) hDecL hDecR)).conseq hw0 C encT
    (P' := fun ρ' : Env (slotAdT.prod wireSaltCtT :: Γ_tail) =>
      slotWireHandlePre ℓ n bound (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
    (Q' := fun ρ' y => slotWireHandlePost ℓ n bound (envTl ρ') y)
    (fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)
    (fun ρ' y hp hy => by
      rcases hy with ⟨hL, hR, o, ho⟩
      refine ⟨hL, hR, fun t _ hqenc => ?_⟩
      have hq' := hp.2.1.symm.trans hqenc
      cases t with
      | inl t0 =>
        have hbad : (Sum.inr (envHd ρ') :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) =
            Sum.inl (slotAdV t0.1, t0.2) := hq'
        cases hbad
      | inr _ => rw [ho]; trivial)
    le_rfl
  have he : ∀ ρ : Env Γ_tail,
      slotWireHandlePre ℓ n bound ρ →
      EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)) ρ ≤ 0 ∧
      (∀ x : (slotAdT.prod PlainT).denote,
        (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)).eval ρ = .inl x → Qa ρ x) ∧
      (∀ d : (slotAdT.prod wireSaltCtT).denote,
        (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)).eval ρ = .inr d → Qb ρ d) := by
    intro ρ hp _
    refine ⟨trivial, le_refl 0, ?_, ?_⟩
    · intro x hx
      have hhd : envHd (envTl ρ) = .inl x := by
        simpa only [Expr.eval, env_get_succ, env_get_zero] using hx
      obtain ⟨_, _, t, hqf, hqenc⟩ := hp
      have hq' := hhd.symm.trans hqenc
      cases t with
      | inl t0 =>
        have hxEq : x = (slotAdV t0.1, t0.2) := Sum.inl.inj hq'
        subst hxEq
        refine ⟨hhd, slotQueryFit_enc_bound t0.1 t0.2 hqf, ?_⟩
        change (BitCodec.encode (slotAdOfV (slotAdV t0.1), t0.2)).length ≤ sessSendMaxSlot ℓ
        rw [slotAdOfV_slotAdV]
        have hp0 : (t0.1, t0.2) = t0 := rfl
        rw [hp0]
        have hlen := encode_sum_inl_len
          (α := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × Plain ℓ)
          (β := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) t0
        dsimp only [slotQueryFit] at hqf; omega
      | inr t0 =>
        have hbad : (Sum.inl x :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) =
            Sum.inr (slotAdV t0.1, wireSaltCtV t0.2) := hq'
        cases hbad
    · intro d hd
      have hhd : envHd (envTl ρ) = .inr d := by
        simpa only [Expr.eval, env_get_succ, env_get_zero] using hd
      obtain ⟨_, _, t, hqf, hqenc⟩ := hp
      have hq' := hhd.symm.trans hqenc
      cases t with
      | inl t0 =>
        have hbad : (Sum.inr d :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) =
            Sum.inl (slotAdV t0.1, t0.2) := hq'
        cases hbad
      | inr t0 =>
        have hdEq : d = (slotAdV t0.1, wireSaltCtV t0.2) := Sum.inr.inj hq'
        subst hdEq
        have hbd := slotQueryFit_dec_bound t0.1 t0.2 hqf
        have hsum := slotQueryFit_dec_sum_bound t0.1 t0.2 hqf
        refine ⟨hhd, hbd.1, hbd.2, ?_⟩
        change (BitCodec.encode (slotAdOfV (slotAdV t0.1),
          wireSaltCtOfV (wireSaltCtV t0.2))).length ≤ sessQueryMaxSlot ℓ n
        rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]
        have hp0 : (t0.1, t0.2) = t0 := rfl
        rw [hp0, encode_prod_len t0]
        exact hsum
  exact (SessOKSum.caseSum hw0 C encT (e := .var (.succ .zero)) (Be := 0)
    he hEncArm hDecArm).conseq hw0 C encT
    (fun _ h => h) (fun _ _ _ h => h)
    (by simp only [Nat.zero_add]; exact slotWireRed_budget_le_fsOtherXMax ℓ n q)

end SlotWireHandleSum

/-! ## §4. `compNodes` & `.cost` Bounds for `fsSlotWireRedAtomic` -/

section NodesAndCost

theorem slotWire_init_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    compNodes (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).init ≤
      50 := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (FsSimSlotBase.fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  dsimp only [fsSlotWireRedAtomic, compilePureRed, slotWireRedProg, emptySaltSlotStE,
    compilePureComp, compilePureExpr]
  simp only [tightCN, tightEN, tightENP, Bool.and_self, ↓reduceIte]
  omega

theorem slotWire_finish_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    compNodes (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).finish ≤
      20 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
    fsSlotWireRedAtomic, compilePureRed, slotWireRedProg, compilePureComp, compilePureExpr,
    ReductionDsl.Expr.v1]
  rw [compNodes_inlR]
  simp only [liftC, liftE, reSampC, compNodes, exprNodes]
  omega

theorem slotWire_encArm_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR k : ℕ) :
    compNodes (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedEncC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT idOf 1 1 k
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) ≤
      3500 := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  dsimp only [slotLiftCOpq, slotLiftC]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (FsSimSlotBase.fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  dsimp only [slotCompileC]
  refine (tightCN_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    tbl swOpB swOpN slotSwSB slotSwQB
    (swOpMacro_tightEN_le C encT idOf (SlotG Pt ℓ))
    (swOpMacro_exprNodes_le C encT idOf)
    (slotSwSampMacro_tightCN_le C encT idOf)
    (slotSwQueryMacro_tightCN_le C encT idOf) _).trans ?_
  dsimp only [slotRedEncC, querySlotEncC, leE, slotSaltEncC, slotKeyOfC,
    sampleSlotMsgKeyC, sampleSlotIdealC, isSomeE, eqSaltE, saltOfE, encKE,
    ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2,
    ReductionDsl.Expr.v3, ReductionDsl.Expr.v4, ReductionDsl.Expr.v5,
    ReductionDsl.Expr.v6]
  simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte,
    srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpB, swOpN, slotSwSB, slotSwQB]
  omega

theorem slotWire_decArm_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR k : ℕ) :
    compNodes (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedDecC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT idOf 1 1 k
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true qR (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) ≤
      3500 := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  dsimp only [slotLiftCOpq, slotLiftC]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (FsSimSlotBase.fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  dsimp only [slotCompileC]
  refine (tightCN_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    tbl swOpB swOpN slotSwSB slotSwQB
    (swOpMacro_tightEN_le C encT idOf (SlotG Pt ℓ))
    (swOpMacro_exprNodes_le C encT idOf)
    (slotSwSampMacro_tightCN_le C encT idOf)
    (slotSwQueryMacro_tightCN_le C encT idOf) _).trans ?_
  dsimp only [slotRedDecC, querySlotDecC, leE, isSlotChalSaltE, slotSaltDecC, slotKeyOfC,
    sampleSlotMsgKeyC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltOfE, decKE,
    ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2,
    ReductionDsl.Expr.v3, ReductionDsl.Expr.v4, ReductionDsl.Expr.v5,
    ReductionDsl.Expr.v6]
  simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte,
    srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpB, swOpN, slotSwSB, slotSwQB]
  omega

theorem slotWire_init_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).init.cost ≤
      20 := by
  exact Nat.le_of_ble_eq_true (by rfl : Nat.ble _ _ = true)

theorem slotWire_finish_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).finish.cost ≤
      20 := by
  exact Nat.le_of_ble_eq_true (by rfl : Nat.ble _ _ = true)

theorem slotWire_handle_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) (hm : m ≤ 2 * (qR + maxForwardJumps + 1)) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).handle.cost ≤
      20 * (5000000 + 200 * qR) + 20 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost, liftC_reSampC_cost]
  have h20 := (Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le'
    (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    (atomicFsOps_cost_pos C encT) (fsTblAdv_postLe C encT (SlotG Pt ℓ))
    (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m).handle).2
  have hmfj : maxForwardJumps = 25000 := rfl
  have hj1 : m / 2 ≤ qR + 25002 := by omega
  have hj2 : m / 2 + 1 ≤ qR + 25002 := by omega
  have hb1 := bits_le_qR_add_15 hj1
  have hb2 := bits_le_qR_add_15 hj2
  have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT idOf (m / 2) qR hb1 hb2
    (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR)
    (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false qR)
    (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR)
    (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true qR)
    (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR)
    (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true false qR)
    (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true qR)
    (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false true qR)
  have hc : (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m).handle.cost ≤
      5000000 + 200 * qR :=
    (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
      swOpCU slotSwSC slotSwQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (slotSwSampMacro_cost_le C ℓ encT idOf hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT idOf hℓ) _).trans hh
  omega

end NodesAndCost

/-! ## §5. `NatCodecHolesRBSum` & `FsInstAdv1SimRW` Assembly for `slotWireRed` -/

/-- Reachability invariant bundling `rem ≤ qR`, `ValFitsW`, and `SlotWireReach qR rem`. -/
@[expose] def slotWireReach {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w qR rem : ℕ)
    (st : (Ty.prod (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt))
      (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt))).denote) : Prop :=
  rem ≤ qR ∧
  ValFitsW w (aEnc ℓ Pt)
    (.prod (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt)) (.tbl (FsSimSlotStep.saltSlotStAT ℓ Pt))) st ∧
  SlotWireReach qR rem st

theorem slotWire_arith_side {ℓ n q m : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    fsQ q < 2 ^ 32 ∧
    fsQ q + 1 < 2 ^ 32 ∧
    m / 2 + 1 < 2 ^ 32 ∧
    fsOtherTS ℓ q ≤ 220 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1) ∧
    2 ^ 16 ≤ fsOtherTD ℓ n ∧
    2 ^ 10 ≤ fsOtherTS ℓ q ∧
    (∀ c, c ≤ 20 →
      fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q) ∧
    (∀ c, c ≤ 20 * (5000000 + 200 * fsQ q) + 20 →
      fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q) := by
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold fsOtherXMax fsOtherTS fsOtherTD fsDelta
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun c hc => by omega, fun c hc => by omega⟩

@[expose] def slotWireRL0 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (ℓ w : ℕ) (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    ReductionDsl.CostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
  fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR (fsSampFn ℓ Pt w hw0)
      (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m))

theorem slotWire_hInitEq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    (slotWireRL0 ℓ w hw0 C idA idB encT q m).init =
      .ret (.pair .unit
        (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil)))) := rfl

theorem slotWire_hHandleEq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    (slotWireRL0 ℓ w hw0 C idA idB encT q m).handle =
      slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ)))) := by
  have hRaw : slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q))
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q))
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q))
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q)) =
      slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ)) := rfl
  dsimp only [slotWireRL0, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed, slotLiftCOpq,
    slotLiftC, fsSlotWireRedAtomic, compilePureRed,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle, slotWireRedProg]
  exact congrArg (fun c => Comp.inlR _ _ (liftC _ _ _ _ (reSampC _
    (compilePureComp (slotSwMacroBundle C ℓ encT (idsOf idA idB)) c)))) hRaw

theorem slotWire_hFinEq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    (slotWireRL0 ℓ w hw0 C idA idB encT q m).finish = .ret (.var (.succ .zero)) := rfl

@[expose] def slotQIn {Pt : Type} [BitCodec Pt] (ℓ w n : ℕ) :
    (SlotG Pt ℓ).Domain → Prop :=
  fun t => slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t

@[reducible] private noncomputable def slotPadDomInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    BitCodec (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
      (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote) :=
  padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (slotOtccaWireSurjR ℓ Pt w hw0)

@[reducible] private noncomputable def slotPadPairInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    BitCodec (Σ q : (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
      (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote),
      (Compile.Interface.wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0))).Range q) :=
  padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (slotOtccaWireSurjR ℓ Pt w hw0)

attribute [local instance] slotPadDomInst slotPadPairInst
attribute [local irreducible] gsupp wireEval



private theorem slotWire_delta2_if {ℓ n q c : ℕ} (hc : c ≤ 20) :
    35 * (2 * c + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; omega

private theorem slotWire_delta2_step {ℓ n q c : ℕ}
    (hc : c ≤ 20 * (5000000 + 200 * fsQ q) + 20) :
    35 * (2 * c + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; omega

/-- **Pure runtime projection (`CompXBSum`) for `slotWireRed` (`#33`)** for `SessionTouchedLWire`. -/
public theorem slotWire_step_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (m : ℕ) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let A := fsSlotPadA ℓ Pt C encT w hw0 n
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    let RL := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
          (fsQ q)).slotWireRed m))
    (compReq (cd.slotWireRed m).E (cd.slotWireRed m).EC RL.init ≤ 25000 ∧
      compReq (cd.slotWireRed m).E (cd.slotWireRed m).EC RL.handle ≤ 25000 ∧
      compReq (cd.slotWireRed m).E (cd.slotWireRed m).EC RL.finish ≤ 25000) ∧
    (35 * (2 * RL.init.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q ∧
      35 * (2 * RL.handle.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q ∧
      35 * (2 * RL.finish.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q) ∧
    ∃ (Reach : ℕ → RL.σ.denote → Prop)
      (XI : Env [.unit] → ℕ) (XS : Env [RL.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ)
      (XF : Env [RL.σ, .bool] → ℕ),
      CompXBSum A (cd.slotWireRed m).E (cd.slotWireRed m).EC RL.init XI ∧
      CompXBSum A (cd.slotWireRed m).E (cd.slotWireRed m).EC RL.handle XS ∧
      CompXBSum A (cd.slotWireRed m).E (cd.slotWireRed m).EC RL.finish XF ∧
      XI (.cons () .nil) ≤ fsOtherXMax ℓ n q ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        XS (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
      (∀ rem st b, Reach rem st → XF (.cons st (.cons b .nil)) ≤ fsOtherXMax ℓ n q) ∧
      compFitsW w (aEnc ℓ Pt) A RL.init (.cons () .nil) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A RL.handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem st b, Reach rem st →
        compFitsW w (aEnc ℓ Pt) A RL.finish (.cons st (.cons b .nil))) ∧
      (∀ v ∈ gsupp I_pad A (wireEval RL.init (.cons () .nil)), Reach (fsQ q) v.2) ∧
      (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval RL.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          FsSimSlotBase.SlotRespOK ℓ t v.1 ∧
          2 * (5 + (Computational.Proofs.WordRAM.Session.FsPhaseCodec.slotRTSer
            (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          Reach rem v.2) := by
  intro hw0 cd hI I_R I_pad _ _ A Q_in RL
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hqR32, hqR1_32, hk32, _, _, _, _, _⟩ :=
    slotWire_arith_side (ℓ := ℓ) (n := n) (q := q) (m := m) hq32 hm_le
  have hR0_eq :
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).slotWireRed m =
      fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  let RL0 := slotWireRL0 ℓ w hw0 C idA idB encT q m
  have hRL : RL = RL0 := by dsimp only [RL, RL0, slotWireRL0, I_R]; rw [hR0_eq]
  rw [hRL]
  have hE_eq : (cd.slotWireRed m).E = slotE ℓ Pt C encT w := rfl
  have hEC_eq : (cd.slotWireRed m).EC = slotEC ℓ Pt C encT w hw0 n := rfl
  rw [hE_eq, hEC_eq]
  let E0 := slotE ℓ Pt C encT w
  let EC0 := slotEC ℓ Pt C encT w hw0 n
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  have hcInit := slotWire_init_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m
  have hcStep := slotWire_handle_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m hm_le
  have hcFin := slotWire_finish_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m
  have hFin : GsuppFiniteAll _ _ :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  have hXI := CompXBSum.of_compXB (compXB_exactX A E0 EC0 hFin RL0.init)
  have hXF := CompXBSum.of_compXB (compXB_exactX A E0 EC0 hFin RL0.finish)
  have hStepAll : SessOKSum hw0 n C encT
      (slotWireHandlePre ℓ n (fsQ q)) RL0.handle (slotWireHandlePost ℓ n (fsQ q))
      (fsOtherXMax ℓ n q - 2 ^ 20) :=
    sessOKSum_of_cm_eq hw0 C encT (slotWire_hHandleEq hw0 C idA idB encT q m)
      (slotWireRed_handle_okSum_at hWin hw0 hPtL hPtLe hPtEq hℓ hW
        C encT (idsOf idA idB) (m / 2) (fsQ q) hk32 hqR32 hqR1_32)
  obtain ⟨XS, hXS, hXSb⟩ := hStepAll.xb
  have hInitOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init
      (fun _ y => SlotWireReach (fsQ q) (fsQ q) y.2) 0 :=
    FsSimSlotStep.sessOK_of_eq hw0 C encT (slotWire_hInitEq hw0 C idA idB encT q m)
      (SessOK.ret _ _
        (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩)
        (fun _ _ _ =>
          ⟨fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩,
           fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩⟩)
        (fun _ _ _ => le_refl 0))
  have hFinOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n)
      (fun _ : Env [RL0.σ, .bool] => True) RL0.finish (fun _ _ => True) 0 :=
    FsSimSlotStep.sessOK_of_eq hw0 C encT (slotWire_hFinEq hw0 C idA idB encT q m)
      (SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
  have hStepAt : ∀ (rem : ℕ), rem < fsQ q →
      SessOKSum hw0 n C encT
        (slotWireHandlePre ℓ n (fsQ q - (rem + 1))) RL0.handle
        (slotWireHandlePost ℓ n (fsQ q - (rem + 1))) (fsOtherXMax ℓ n q - 2 ^ 20) :=
    fun rem hrem =>
      sessOKSum_of_cm_eq hw0 C encT (slotWire_hHandleEq hw0 C idA idB encT q m)
        (slotWireRed_handle_okSum_at hWin hw0 hPtL hPtLe hPtEq hℓ hW
          C encT (idsOf idA idB) (m / 2) (fsQ q - (rem + 1)) hk32 hqR32 (by omega))
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, slotWireReach w (fsQ q), _, XS, _, hXI, hXS, hXF,
    (exactX_le_dynX_slot (n := n) hw0 C encT RL0.init (.cons () .nil)).trans
      ((hInitOK.dyn (.cons () .nil) rfl ⟨trivial, trivial⟩).trans (Nat.zero_le _)),
    fun rem t s hQt hR => by
      have hEnv : EnvFitsW w (aEnc ℓ Pt)
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      have hPre : slotWireHandlePre ℓ n (fsQ q)
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.1 i),
         fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.2 i), t, hQt.1, rfl⟩
      exact (hXSb _ hPre hEnv).trans (Nat.sub_le _ _),
    fun _ s b hR =>
      (exactX_le_dynX_slot (n := n) hw0 C encT RL0.finish (.cons s (.cons b .nil))).trans
        ((hFinOK.dyn (.cons s (.cons b .nil)) trivial ⟨hR.2.1, trivial, trivial⟩).trans
          (Nat.zero_le _)),
    hInitOK.fits (.cons () .nil) rfl ⟨trivial, trivial⟩,
    fun rem t st hQt hR => by
      have hEnv : EnvFitsW w (aEnc ℓ Pt)
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      have hPre : slotWireHandlePre ℓ n (fsQ q)
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.1 i),
         fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.2 i), t, hQt.1, rfl⟩
      exact hStepAll.fits _ hPre hEnv,
    fun _ s b hR =>
      hFinOK.fits (.cons s (.cons b .nil)) trivial ⟨hR.2.1, trivial, trivial⟩,
    fun v hv =>
      ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2,
       hInitOK.post (.cons () .nil) rfl ⟨trivial, trivial⟩ v hv⟩,
    fun rem t st hrem hQt hR v hv => by
      have hEnv : EnvFitsW w (aEnc ℓ Pt)
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      have hPre : slotWireHandlePre ℓ n (fsQ q - (rem + 1))
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩
      have hbEq : fsQ q - (rem + 1) + 1 = fsQ q - rem := by omega
      have hp := (hStepAt rem hrem).post _ hPre hEnv v hv
      have hrok : FsSimSlotBase.SlotRespOK ℓ t v.1 := hp.2.2 t hQt.1 rfl
      exact ⟨hrok, FsSimSlotBase.slotRTSer_time_le t v.1 hrok,
        Nat.le_of_succ_le hrem,
        ((hStepAt rem hrem).valFitsW hw0 C encT hPre hEnv hv).2,
        ⟨fun i => hbEq ▸ hp.1 i, fun i => hbEq ▸ hp.2.1 i⟩⟩⟩
  · exact (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC RL0.init).trans
      ((Nat.mul_le_mul_left 7 (slotWire_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)).trans
        (by decide))
  · let encArm := slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
      (slotRedEncC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))
    let decArm := slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
      (slotRedDecC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))
    have hCase : RL0.handle = .caseSum (.var (.succ .zero)) encArm decArm :=
      (slotWire_hHandleEq hw0 C idA idB encT q m).trans
        (slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl)
    rw [hCase]
    have h1E := (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC encArm).trans
      (Nat.mul_le_mul_left 7 (slotWire_encArm_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2)))
    have h1D := (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC decArm).trans
      (Nat.mul_le_mul_left 7 (slotWire_decArm_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2)))
    change max 4 (max (1 + 1) (max (compReq E0 EC0 encArm + 3) (compReq E0 EC0 decArm + 3))) ≤ 25000
    omega
  · exact (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC RL0.finish).trans
      ((Nat.mul_le_mul_left 7 (slotWire_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)).trans
        (by decide))
  · exact slotWire_delta2_if hcInit
  · exact slotWire_delta2_step hcStep
  · exact slotWire_delta2_if hcFin


end Computational.Proofs.WordRAM.Session.FsSimSlotWireInst

