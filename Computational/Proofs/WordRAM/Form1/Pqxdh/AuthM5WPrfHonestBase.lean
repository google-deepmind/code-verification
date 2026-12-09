/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import

/-!
# Honest-Run State Preservation & Response Bit-Length `≤ n` for Audit-M5 PRF Arms (`AuthM5WPrfHonest`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges `stHon_init` and `stHon_step` for all 4 Audit-M5 PRF arms:
- `m5CkSendHonSt`, `m5CkSend_stHon_init`, `m5CkSend_stHon_step` (`canonM5CkSendR`),
- `m5SlotHonSt`, `m5CkRecv_stHon_init`, `m5CkRecv_stHon_step` (`canonM5CkRecvR`),
- `m5MkSendHonSt`, `m5MkSend_stHon_init`, `m5MkSend_stHon_step` (`canonM5MkSendR`),
- `m5SlotHonSt`, `m5MkRecv_stHon_init`, `m5MkRecv_stHon_step` (`canonM5MkRecvR`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfHonestBase

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyMsg QueryBudget Setup kyberCtLen primImpl)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec msgKeysOfV pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B PTag authRdec bundleOfV bundleV msgKeyPrfOracle pqPrimIface
  pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext aNone aRecvUnfresh ahsBase ahsUpd
  asOpkEntries asPrincipals asRoCache asRootRoCache asSpkBundles authHybridStateTy authRespTy
  authStateTy bindV buMk caseOptV caseSumV drKeyTy eCaseOpt eLet eMap idealAuthSessionTy
  idealShadowTy letV liftPrimComp msgKeysTy pkmAeadCt preKeyMsgTy recvFinishTagTy recvQTy
  sendQTy stUpd v)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfMk authQenc_eq
  embedEnv embedTy embedVal embedVal_projVal exprRename_eval mapAuthPrimQuery mapComp mapExpr
  mapExpr_eval projVal projVal_embedVal tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy dispatchAuthQ emptyRoBothAvlE liftExpr1 liftExpr2 roAvlTy roBothAvlTy
  roListAtomicTy roRootAvlTy roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy evalIdealRootCacheKC evalMkSaltCacheKC
  evalRecvScheduleG3_7KC finishAuthM5RecvKC finishAuthM5SendNoPE finishRecvG3_7TailKC
  iasAeadCt iasMsgPlain iasMsgPlainWire idealRootCacheTy liftM5Comp1 liftM5PrimChal1
  m5Base m5CorruptB m5GenOpkB m5GenSpkB m5Hyb m5InitPrin1KeyB m5Irc m5Mkc m5PersistPreparedSendE
  m5RecvSchedResTy m5RegisterB m5RoCacheE m5RootRoCacheE m5SetBase m5SetRoCacheE
  m5SetRootRoCacheE m5Upd preparedM5RecvTy preparedM5SendTy roM5ShadowArmC roRootM5ShadowArmC
  syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH
  (finishAuthM5SendNoPHC finishUnifSendHC prepareAuthM5RecvHC prepareAuthM5SendHC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (ckAtomMstE ckAtomRebuildShadowE ckAtomSetMstE ckSendBaseArmC ckSendInitDslK ckSendKindInitC
   ckSendShadowStTy ckSendStTy evalRecvScheduleMkChalKC evalTypeAMkChalKC evalTypeARecvMkChalKC
   mkAtomMstE mkAtomRebuildShadowE mkAtomSetMstE mkSendBaseArmC mkSendInitDslK mkSendKindInitC
   mkSendShadowStTy mkSendStTy sampleCkG3_7KC sampleCkSendKC sampleMkSendChalKC
   syncCkSendShadowRespC syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendArm_recvH ckSendArm_sendH ckSendKindHandleCH ckSendKindInitCH ckSendLegRecvHC
   ckSendLegSendHC ckSendShadowStHTy finishPreparedSendCkHC finishPreparedSendMkChalHC
   mkSendArm_recvH mkSendArm_sendH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC
   mkSendLegSendHC mkSendShadowStHTy prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (evalSlotRecvSchedPreKC evalSlotTargetForgedChalKC evalSlotTargetForgedPrimKC m5SlotMetaTy
   m5SlotResLegTy m5SlotShadowStTy prfCkRecvInitLegC prfCkRecvKindInitC prfMkRecvInitLegC
   prfMkRecvKindInitC slotBaseArmChalC slotBaseArmPrimC slotHaltedAtomE slotRoArmC
   slotRoRootArmC slotSetHaltedAtomE slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (ckRecvArm_recvH ckRecvArm_sendH m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotRecvPrimClosedHC
   m5SlotRecvPrimHC m5SlotSendClosedHC m5SlotSendHC m5SlotShadowStHTy mkRecvArm_recvH
   mkRecvArm_sendH prfCkRecv1KeyKindProgH prfCkRecvKindHandleCH prfCkRecvKindInitCH
   prfMkRecv1KeyKindProgH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadDec_byte_len_le)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkRecvR canonM5CkSendR
  canonM5MkRecvR canonM5MkSendR)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_inRange mkSendH_inRange)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_inRange mkRecvH_inRange)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (gsupp_canonAuCk_init_to_raw_gen
  gsupp_canonAuCk_subset honest_chainKdfSeed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (gsupp_shadowArmC gsupp_shadowBindC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (gsupp_mapSamp_bytes32
  gsupp_mapSamp_drKey96 gsupp_mapSamp_index gsupp_mapSamp_msgKeys80 gsupp_mapSamp_random64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegWP SampOk pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase (CkBaseInv HonestMkAns
  HonestPrimAns LegWPH OpkEntryOK RespFit RespFitR ckBaseInv_ahsUpd ckBaseInv_stUpd
  drKey32_to_bytes32 encode_rdec_le_of_respFit eval_asOpkEntries eval_asPrincipals
  eval_asRoCache eval_asRootRoCache eval_asSpkBundles eval_iasCk1_1 eval_iasDrKey eval_iasRk1
  eval_v_refl eval_v_step gsupp_canonAuMk_subset honest_aeadDec honest_aeadEnc
  honest_chainKdfNext honest_kemDecaps honest_kemEncaps honest_kemKeyGen honest_sigSign
  honest_spqrInitSend honest_x25519Base iasCk11V iasDrKeyV iasRk1V legWP_bindV_triv
  legWP_caseOptV legWP_caseSumV legWP_hkdfRoC_bytes legWP_ite legWP_letE legWP_letU legWP_letV
  legWP_letas legWP_query legWP_rootRoC_bytes legWP_sample legWP_triv_true pullMkDom_true
  roListV rootListV)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP (MkLegWP mkLegWP_liftPrimComp
  mkLegWP_sound pullMkAns pullMkDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoAvlInv RoBothAvlInv RoRootAvlInv roBothAvlInv_empty roRootShadowStepC_preserves
  roShadowStepC_preserves syncRoBothC_preserves)

attribute [local instance] propDecidable

/-! ## §1. `M5StateInv`, `M5ShadowInv`, Arm State Invariants, & `honest_aeadEnc_len_ge` -/

abbrev iasAeadCtV (s : idealAuthSessionTy.denote) : Bytes :=
  s.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev iasMsgPlainV (s : idealAuthSessionTy.denote) : Bytes :=
  s.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[simp] private theorem eval_iasAeadCt {Γ : List (Ty pqSig)}
    (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasAeadCt s).eval ρ = iasAeadCtV (s.eval ρ) := rfl

@[simp] private theorem eval_iasMsgPlain {Γ : List (Ty pqSig)}
    (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasMsgPlain s).eval ρ = iasMsgPlainV (s.eval ρ) := rfl

@[simp] private theorem eval_iasMsgPlainWire {Γ : List (Ty pqSig)}
    (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasMsgPlainWire s).eval ρ = iasMsgPlainV (s.eval ρ) := rfl

/-- Honest ciphertext length is always at least plaintext length (via `aead_corr` + `aeadDec_byte_len_le`). -/
theorem honest_aeadEnc_len_ge {a m c : ℕ+} {x : (PTag.aeadEnc a m c).dom.denote} {y : Bytes}
    (h : pullAns HonestPrimAns (.aeadEnc a m c) x y) : x.2.2.length ≤ y.length := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.aeadEnc (msgKeysOfV x.1) x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using
    aeadDec_byte_len_le hP (msgKeysOfV x.1) x.2.1 (P.aeadEnc (msgKeysOfV x.1) x.2.1 x.2.2) x.2.2
      (hP.aead_corr (msgKeysOfV x.1) x.2.1 x.2.2)

/-- Honest state invariant on `authM5StateTy`: `CkBaseInv` on base state + `Pair32Bytes32` on `idealRootCache`. -/
@[expose] def M5StateInv (mst : authM5StateTy.denote) : Prop :=
  CkBaseInv mst.1.1 ∧ (∀ e ∈ mst.2.1, Pair32Bytes32 e.2)

/-- Honest shadow invariant on `idealShadowTy`, including `msgPlain.length ≤ aeadCt.length` for `sameEph`. -/
@[expose] def M5ShadowInv (sh : idealShadowTy.denote) : Prop :=
  ∀ p ∈ sh,
    DrKeyBytes32 (iasDrKeyV p.1) ∧ (iasRk1V p.1).length ≤ 32 ∧
    (iasCk11V p.1).length ≤ 32 ∧ (iasMsgPlainV p.1).length ≤ (iasAeadCtV p.1).length

/-- Honest state invariant for `ckSend` (`canonM5CkSendR`). -/
@[expose] def m5CkSendHonSt (s : ckSendShadowStHTy.denote) : Prop :=
  (s.1.1.2.2.2.1.1.length ≤ 32 ∧ s.1.1.2.2.2.1.2.length ≤ 32) ∧
  M5StateInv (projVal authM5StateTy s.1.1.2.2.2.2) ∧
  M5ShadowInv (projVal idealShadowTy s.2) ∧
  (∃ L m hBnd, RoBothAvlInv L m hBnd s.1.2)

/-- Honest state invariant for `mkSend` (`canonM5MkSendR`). -/
@[expose] def m5MkSendHonSt (s : mkSendShadowStHTy.denote) : Prop :=
  M5StateInv (projVal authM5StateTy s.1.1.2.2.2.2) ∧
  M5ShadowInv (projVal idealShadowTy s.2) ∧
  (∃ L m hBnd, RoBothAvlInv L m hBnd s.1.2)

/-- Shared honest state invariant for `ckRecv` (`canonM5CkRecvR`) and `mkRecv` (`canonM5MkRecvR`). -/
@[expose] def m5SlotHonSt (s : m5SlotShadowStHTy.denote) : Prop :=
  M5StateInv (projVal authM5StateTy s.1.1.1) ∧
  M5ShadowInv (projVal idealShadowTy s.2) ∧
  (∃ L m hBnd, RoBothAvlInv L m hBnd s.1.1.2)

theorem m5StateInv_empty (secb : Bool) :
    M5StateInv ((_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.emptyAuthM5StateE
      (Γ := [.bool]) (.var .zero)).eval (.cons secb .nil)) :=
  ⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h)⟩,
   fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem m5StateInv_setBase {Γ : List (Ty pqSig)}
    (mst : Expr pqxdhOps Γ authM5StateTy) (base' : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ)
    (hIrc : ∀ e ∈ (mst.eval ρ).2.1, Pair32Bytes32 e.2) (hBase : CkBaseInv (base'.eval ρ)) :
    M5StateInv ((m5SetBase mst base').eval ρ) :=
  ⟨hBase, hIrc⟩

theorem respFit_aRecvUnfresh {S : Setup} (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    {dk' : drKeyTy.denote} {rk' ck' pt' : Bytes}
    (hkem : msg0.hdr.kemCt.length = kyberCtLen) (hdk' : DrKeyBytes32 dk')
    (hrk' : rk'.length ≤ 32) (hck' : ck'.length ≤ 32) (hpt' : pt'.length ≤ msg0.aeadCt.length) :
    RespFit q ((aRecvUnfresh (.var .zero) (.var (.succ .zero))
        (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
        (.cons dk' (.cons rk' (.cons ck' (.cons pt' .nil))))) := by
  dsimp only [RespFit, aRecvUnfresh, authRdec, RespFitR, Expr.eval, Env.get]
  rcases hq with ⟨u, j, o, rfl⟩ | ⟨u, j, l, rfl⟩ <;>
    exact ⟨hkem, hdk'.1, hdk'.2.1, hdk'.2.2, hrk', hck', hpt'⟩

/-! ## §2. `LegWPH` Soundness into `gsupp pqAuthPrimIface` & Polymorphic `GsuppOK` Combinators -/

private theorem projVal_sampOk_loc (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) (ρ : Env Γ) {y : (embedTy s.ty).denote}
    (hy : y ∈ gsupp pqAuthPrimIface A
      (wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiAuthPrim s) ρ)) :
    SampOk s (projVal s.ty y) := by
  cases s with
  | bool => trivial
  | index N => exact gsupp_mapSamp_index A N ρ hy
  | bytes32 => exact gsupp_mapSamp_bytes32 A ρ hy
  | random64 => exact gsupp_mapSamp_random64 A ρ hy
  | drKey96 => exact gsupp_mapSamp_drKey96 A ρ hy
  | msgKeys80 => exact gsupp_mapSamp_msgKeys80 A ρ hy

private theorem query_gsupp_sound (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqSig)} (g : PTag) (e : Expr pqxdhOps Γ g.dom) (ρ : Env Γ) :
    ∀ y ∈ gsupp pqAuthPrimIface A
      (wireEval (mapComp tlAuthPrim (Comp.query (I := pqPrimIface) g e)) (embedEnv ρ)),
      pullAns A g (e.eval ρ) (projVal g.cod y) := by
  have hme := mapExpr_eval e ρ
  cases g with
  | kemEncaps | kemDecaps | aeadDec _ _ _ =>
      intro y hy
      dsimp only [mapComp, tlAuthPrim, mapAuthPrimQuery, wireEval] at hy
      erw [hme] at hy
      have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
      cases y <;> exact hA
  | spqrInitSend _ _ =>
      intro y hy
      dsimp only [mapComp, tlAuthPrim, mapAuthPrimQuery, wireEval] at hy
      erw [hme] at hy
      have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
      rcases y with _ | ⟨_, _ | _, _⟩ <;> exact hA
  | spqrInitRecv _ _ =>
      intro y hy
      dsimp only [mapComp, tlAuthPrim, mapAuthPrimQuery, wireEval] at hy
      erw [hme] at hy
      have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
      rcases y with _ | ⟨_, _ | _⟩ <;> exact hA
  | _ =>
      intro y hy
      dsimp only [mapComp, tlAuthPrim, mapAuthPrimQuery, wireEval] at hy
      erw [hme] at hy
      have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
      dsimp only [pullAns, projVal, Computational.Proofs.SignalPqxdh.AtomicLift.projBase,
        embedVal, Computational.Proofs.SignalPqxdh.AtomicLift.embedBase] at hA ⊢
      exact hA

theorem legWPH_sound (A : AnsPred pqAuthPrimIface) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) {P : t.denote → Prop},
      LegWP (pullAns A) (fun _ _ => True) c ρ P →
      ∀ y ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) (embedEnv ρ)),
        P (projVal t y)
  | _, _, .ret e, ρ, _, h, y, hy => by
      have heq := mem_gsupp_pure hy
      rw [mapExpr_eval e ρ] at heq; rw [heq, projVal_embedVal]; exact h
  | _, _, .sample s _, ρ, _, h, y, hy =>
      h (projVal s.ty y) (projVal_sampOk_loc A s (embedEnv ρ) hy)
  | _, _, .query g e, ρ, _, h, y, hy =>
      h.2 (projVal g.cod y) (query_gsupp_sound A g e ρ y hy)
  | _, _, .bind c k, ρ, _, h, y, hy => by
      obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
      have hx' := legWPH_sound A c ρ h x hx
      exact legWPH_sound A k (.cons (projVal _ x) ρ) hx' y
        (by simpa only [embedEnv, embedVal_projVal] using hy')
  | _, _, .ite b c d, ρ, _, h, y, hy => by
      dsimp only [mapComp, wireEval, LegWP] at h hy
      rw [mapExpr_eval b ρ] at hy
      cases hb : b.eval ρ with
      | true =>
          simp only [hb, embedVal, ↓reduceIte] at h hy
          exact legWPH_sound A c ρ h y hy
      | false =>
          simp only [hb, embedVal, Bool.false_eq_true, ↓reduceIte] at h hy
          exact legWPH_sound A d ρ h y hy
  | _, _, .caseOpt e n s, ρ, _, h, y, hy => by
      dsimp only [mapComp, wireEval, LegWP] at h hy
      rw [mapExpr_eval e ρ] at hy
      cases he : e.eval ρ with
      | none => simp only [he, embedVal] at h hy; exact legWPH_sound A n ρ h y hy
      | some x => simp only [he, embedVal] at h hy; exact legWPH_sound A s (.cons x ρ) h y hy
  | _, _, .caseSum e l r, ρ, _, h, y, hy => by
      dsimp only [mapComp, wireEval, LegWP] at h hy
      rw [mapExpr_eval e ρ] at hy
      cases he : e.eval ρ with
      | inl x => simp only [he, embedVal] at h hy; exact legWPH_sound A l (.cons x ρ) h y hy
      | inr x => simp only [he, embedVal] at h hy; exact legWPH_sound A r (.cons x ρ) h y hy
  | _, _, .findM _ l _, ρ, P, h, y, hy => by
      cases y with
      | none => exact h.2.1
      | some v =>
          have hmem := List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy)
          rw [mapExpr_eval l ρ] at hmem
          simp only [embedVal, List.mem_map] at hmem
          obtain ⟨x, hxmem, hxeq⟩ := hmem
          have heq : projVal _ v = x := by rw [← hxeq, projVal_embedVal]
          change P (some (projVal _ v)); rw [heq]; exact h.2.2 x hxmem
  | _, _, .anyM _ _ _, _, _, h, y, _ => by cases y <;> [exact h.2.1; exact h.2.2]
  | _, _, .mapM _ _ _, _, _, h, _, _ => h.2 _
  | _, _, .consumeFirstM _ _ _ _, _, _, h, _, _ => h.2 _
  | _, _, .iter _ _ _, _, _, h, _, _ => h.2 _
  | _, _, .foldM _ _ _ _, _, _, h, _, _ => h.2 _

@[expose] def GsuppOK {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (A : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp I A (wireEval c ρ), P y

theorem GsuppOK.run {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : GsuppOK I A c ρ P) {y : t.denote} (hy : y ∈ gsupp I A (wireEval c ρ)) : P y := h y hy

theorem GsuppOK.ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t}
    {ρ : Env Γ} {P : t.denote → Prop} (h : P (e.eval ρ)) : GsuppOK I A (.ret e) ρ P :=
  fun _ hy => mem_gsupp_pure hy ▸ h

theorem GsuppOK.bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : GsuppOK I A c ρ R) (hk : ∀ x, R x → GsuppOK I A k (.cons x ρ) P) :
    GsuppOK I A (.bind c k) ρ P := fun _ hy =>
  let ⟨x, hx, hy'⟩ := mem_gsupp_bind hy; hk x (hc x hx) _ hy'

theorem GsuppOK.letC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (hk : GsuppOK I A k (.cons (e.eval ρ) ρ) P) :
    GsuppOK I A (.bind (.ret e) k) ρ P :=
  GsuppOK.bind (GsuppOK.ret rfl) fun _ hx => hx ▸ hk

theorem GsuppOK.ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t}
    {ρ : Env Γ} {P : t.denote → Prop}
    (ht : b.eval ρ = true → GsuppOK I A c ρ P) (hf : b.eval ρ = false → GsuppOK I A d ρ P) :
    GsuppOK I A (.ite b c d) ρ P := by
  intro y hy; dsimp only [wireEval] at hy
  cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
  · exact hf hb y hy
  · exact ht hb y hy

theorem GsuppOK.shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {arg St Resp : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (arg :: St :: Γ) (.prod Resp St)}
    {x : arg.denote} {s : St.denote} {sh : shA.denote} {ρ : Env Γ}
    {R : (Resp.prod St).denote → Prop} {P : (Resp.prod (.prod St shA)).denote → Prop}
    (hArm : GsuppOK I A arm (.cons x (.cons s ρ)) R)
    (hPost : ∀ out, R out → P (out.1, (out.2, sh))) :
    GsuppOK I A (shadowArmC (sh := shA) arm) (.cons x (.cons (s, sh) ρ)) P :=
  gsupp_shadowArmC A (P := fun r st' sh' => P (r, (st', sh')))
    (fun out hout => hPost out (hArm out hout))

theorem GsuppOK.shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {arg St Resp t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I (arg :: St :: shA :: Γ) (.prod t shA)}
    {k : Comp pqAtomicOps I (t :: arg :: St :: Γ) (.prod Resp St)}
    {x : arg.denote} {s : St.denote} {sh : shA.denote} {ρ : Env Γ}
    {R : (t.prod shA).denote → Prop} {P : (Resp.prod (.prod St shA)).denote → Prop}
    (hc : GsuppOK I A c (.cons x (.cons s (.cons sh ρ))) R)
    (hk : ∀ out, R out → GsuppOK I A k (.cons out.1 (.cons x (.cons s ρ))) (fun q => P (q.1, (q.2, out.2)))) :
    GsuppOK I A (shadowBindC c k) (.cons x (.cons (s, sh) ρ)) P :=
  gsupp_shadowBindC A (P := fun r st' sh' => P (r, (st', sh')))
    (fun out hout q hq => hk out (hc out hout) q hq)

private theorem mem_gsupp_liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (Ans : AnsPred A.toIface) {a r : Ty pqSig} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {y : (embedTy r).denote}
    (hy : y ∈ gsupp A.toIface Ans (wireEval (liftM5Comp1 tl c e) ρ)) :
    y ∈ gsupp A.toIface Ans (wireEval (mapComp tl c) (.cons (e.eval ρ) .nil)) := by
  dsimp only [liftM5Comp1, wireEval] at hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  have hxeq := mem_gsupp_pure hx; subst hxeq
  have hren := wireEval_rename (mapComp tl c) (fun | .zero => .zero)
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ) (fun {_} v => match v with | .zero => rfl)
  exact hren ▸ hy'

theorem GsuppOK.liftPrim1 {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {P : r.denote → Prop}
    (h : LegWPH c (.cons (projVal a (e.eval ρ)) .nil) P) :
    GsuppOK pqAuthPrimIface HonestPrimAns (liftM5Comp1 tlAuthPrim c e) ρ (fun y => P (projVal r y)) := by
  intro y hy
  have hy' := mem_gsupp_liftM5Comp1 tlAuthPrim HonestPrimAns c e ρ hy
  have hEnv : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  exact legWPH_sound HonestPrimAns c (.cons (projVal a (e.eval ρ)) .nil) h y (hEnv ▸ hy')

theorem GsuppOK.liftMk1 {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {P : r.denote → Prop}
    (h : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) c
      (.cons (projVal a (e.eval ρ)) .nil) P) :
    GsuppOK pqPrfMkIface HonestMkAns (liftM5Comp1 tlPrfMk c e) ρ (fun y => P (projVal r y)) := by
  intro y hy
  have hy' := mem_gsupp_liftM5Comp1 tlPrfMk HonestMkAns c e ρ hy
  have hs := (mkLegWP_sound HonestMkAns (fun _ _ => True) c
    (.cons (projVal a (e.eval ρ)) .nil) P h).2
  have hEnv : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  exact hs y (hEnv ▸ hy')

theorem GsuppOK.liftPrimChal1 {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {P : r.denote → Prop}
    (h : LegWPH c (.cons (projVal a (e.eval ρ)) .nil) P) :
    GsuppOK pqPrfMkIface HonestMkAns (liftM5PrimChal1 tlPrfMk c e) ρ (fun y => P (projVal r y)) := by
  refine GsuppOK.liftMk1 (liftPrimComp (C := msgKeyPrfOracle) c) e ρ ?_
  rw [pullMkDom_true]
  exact mkLegWP_liftPrimComp _ _ _ h

private noncomputable def dispEvalLoc {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {S : Setup} {σ out : Ty pqAtomicSig}
    (q : (authCodec S).Q.denote) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps I (.nat :: [σ, (authCodec S).Q]) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: [σ, (authCodec S).Q]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [σ, (authCodec S).Q]) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: [σ, (authCodec S).Q]) out)
    (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [σ, (authCodec S).Q]) out)
    (a10 : Comp pqAtomicOps I (.unit :: [σ, (authCodec S).Q]) out)
    (a11 : Comp pqAtomicOps I (PB 32 :: [σ, (authCodec S).Q]) out) :
    OracleComp (unifSpec + wireSpec I) out.denote :=
  match q with
  | .inl x => wireEval a0 (.cons x ρ)
  | .inr (.inl x) => wireEval a1 (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval a2 (.cons x ρ)
  | .inr (.inr (.inr (.inl x))) => wireEval a3 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval a4 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval a5 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval a6 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval a7 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval a8 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval a9 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval a10 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval a11 (.cons x ρ)

private theorem wireEval_dispLoc {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (q : (authCodec S).Q.denote) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    wireEval (dispatchAuthQ (I := I) (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons q .nil)) =
    dispEvalLoc I q (.cons s (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  dsimp only [dispatchAuthQ, dispEvalLoc, wireEval, Expr.eval, Env.get]
  rcases q with x | x | x | x | x | x | x | x | x | x | x | x
  · rfl
  all_goals
    dsimp only [wireEval, Expr.eval, Env.get, Expr.v0]
    exact wireEval_rename _ _ (.cons x (.cons s (.cons _ .nil))) _ (fun {_} wv => by cases wv <;> rfl)

theorem GsuppOK.dispAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (t : AuthQuery S) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) {P : out.denote → Prop}
    (h0 : ∀ u, t = .initPrin u → GsuppOK I A a0 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h1 : ∀ u, t = .corruptIK u → GsuppOK I A a1 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h2 : ∀ u j, t = .genSPK u j → GsuppOK I A a2 (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h3 : ∀ u j o, t = .genOPK u j o → GsuppOK I A a3 (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h4 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → GsuppOK I A a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h5 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → GsuppOK I A a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h6 : ∀ u j o msg, t = .recvOPK u j o msg → GsuppOK I A a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h7 : ∀ u j l msg, t = .recvNoOPK u j l msg → GsuppOK I A a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h8 : ∀ sec, t = .roQuery sec → GsuppOK I A a8 (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h9 : ∀ rk dh, t = .roRootQuery rk dh → GsuppOK I A a9 (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h10 : t = .revealDhSecrets → GsuppOK I A a10 (.cons () (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h11 : ∀ sk, t = .registerKey sk → GsuppOK I A a11 (.cons sk (.cons s (.cons ((authCodec S).qenc t) .nil))) P) :
    GsuppOK I A
      (dispatchAuthQ (I := I) (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
        a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons ((authCodec S).qenc t) .nil)) P := by
  intro y hy
  rw [wireEval_dispLoc] at hy
  have hq : ∀ (qEnv : (authCodec S).Q.denote),
      dispEvalLoc I ((authCodec S).qenc t) (.cons s (.cons qEnv .nil))
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
      match t with
      | .initPrin u => wireEval a0 (.cons u.val (.cons s (.cons qEnv .nil)))
      | .corruptIK u => wireEval a1 (.cons u.val (.cons s (.cons qEnv .nil)))
      | .genSPK u j => wireEval a2 (.cons (u.val, j.val) (.cons s (.cons qEnv .nil)))
      | .genOPK u j o => wireEval a3 (.cons (u.val, (j.val, o.val)) (.cons s (.cons qEnv .nil)))
      | .sendOPK u i bu m0 m1 => wireEval a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons qEnv .nil)))
      | .sendNoOPK u i bu m0 m1 => wireEval a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons qEnv .nil)))
      | .recvOPK u j o msg => wireEval a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) (.cons s (.cons qEnv .nil)))
      | .recvNoOPK u j l msg => wireEval a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) (.cons s (.cons qEnv .nil)))
      | .roQuery sec => wireEval a8 (.cons sec (.cons s (.cons qEnv .nil)))
      | .roRootQuery rk dh => wireEval a9 (.cons (rk, dh) (.cons s (.cons qEnv .nil)))
      | .revealDhSecrets => wireEval a10 (.cons () (.cons s (.cons qEnv .nil)))
      | .registerKey sk => wireEval a11 (.cons sk (.cons s (.cons qEnv .nil))) := by
    intro qEnv
    rw [authQenc_eq t]
    cases t <;> rfl
  rw [hq ((authCodec S).qenc t)] at hy
  cases t with
  | initPrin u => exact h0 u rfl y hy
  | corruptIK u => exact h1 u rfl y hy
  | genSPK u j => exact h2 u j rfl y hy
  | genOPK u j o => exact h3 u j o rfl y hy
  | sendOPK u i bu m0 m1 => exact h4 u i bu m0 m1 rfl y hy
  | sendNoOPK u i bu m0 m1 => exact h5 u i bu m0 m1 rfl y hy
  | recvOPK u j o msg => exact h6 u j o msg rfl y hy
  | recvNoOPK u j l msg => exact h7 u j l msg rfl y hy
  | roQuery sec => exact h8 sec rfl y hy
  | roRootQuery rk dh => exact h9 rk dh rfl y hy
  | revealDhSecrets => exact h10 rfl y hy
  | registerKey sk => exact h11 sk rfl y hy

theorem GsuppOK.syncRoBoth {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {cap : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2)
    (hRoot : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2) :
    GsuppOK I A (syncRoBothC (I := I) cap roListE rootListE roBothE) ρ
      (fun both' => ∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' both') := by
  intro both' hb
  obtain ⟨L, m, hBnd, hInv⟩ := ht
  let Lro := ((roListE.eval ρ).head?.map fun kv => kv.1.length).getD 0
  let Lrt := ((rootListE.eval ρ).head?.map fun kv => max kv.1.1.length kv.1.2.length).getD 0
  refine ⟨max L (max Lro Lrt), _, _, syncRoBothC_preserves A cap roListE rootListE roBothE ρ
    (hInv.mono (Nat.le_max_left _ _) le_rfl le_rfl) (fun kv hkv => ?_) (fun kv hkv => ?_) hb⟩
  · have hmem : kv ∈ roListE.eval ρ := by cases h : roListE.eval ρ <;> simp_all
    exact ⟨le_trans (by simp [Lro, hkv]) (le_max_of_le_right (le_max_left _ _)), hRo kv hmem⟩
  · have hmem : kv ∈ rootListE.eval ρ := by cases h : rootListE.eval ρ <;> simp_all
    exact ⟨⟨le_trans (by simp [Lrt, hkv]) (le_max_of_le_right (le_max_right _ _)),
      le_trans (by simp [Lrt, hkv]) (le_max_of_le_right (le_max_right _ _))⟩, hRoot kv hmem⟩

private theorem eval_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) _
    (fun {_} wv => match wv with | .zero => rfl | .succ w => nomatch w),
    ← show embedEnv (.cons (projVal a (argE.eval ρ)) .nil) = .cons (argE.eval ρ) .nil from
      congrArg (Env.cons · .nil) (embedVal_projVal a (argE.eval ρ)), mapExpr_eval]

private theorem eval_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [exprRename_eval arg0 Var.succ ρ _ (fun {_} _ => rfl),
    exprRename_eval (mapExpr e) _ (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) _
      (fun {_} wv => match wv with | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => nomatch w),
    ← show embedEnv (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil)) =
        .cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil) from
      congrArg₂ Env.cons (embedVal_projVal a _) (congrArg (Env.cons · .nil) (embedVal_projVal b _)), mapExpr_eval]

private theorem embedVal_roList (l : (Ty.list (.prod (B 192) drKeyTy)).denote) :
    embedVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_roList (l : (embedTy (.list (.prod (B 192) drKeyTy))).denote) :
    projVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem embedVal_rtList (l : (Ty.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))).denote) :
    embedVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_rtList (l : (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))).denote) :
    projVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih

theorem eval_m5RoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RoCacheE mstE).eval ρ = roListV (projVal authM5StateTy (mstE.eval ρ)).1.1 := by
  unfold m5RoCacheE; rw [eval_liftExpr1]; exact embedVal_roList _

theorem eval_m5RootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (ρ : Env Γ) :
    (m5RootRoCacheE mstE).eval ρ = rootListV (projVal authM5StateTy (mstE.eval ρ)).1.1 := by
  unfold m5RootRoCacheE; rw [eval_liftExpr1]; exact embedVal_rtList _

private theorem m5StateInv_setRo {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ)
    (hM : M5StateInv (projVal authM5StateTy (mstE.eval ρ)))
    (hRo : ∀ kv ∈ roE.eval ρ, DrKeyBytes32 kv.2) :
    M5StateInv (projVal authM5StateTy ((m5SetRoCacheE mstE roE).eval ρ)) := by
  unfold m5SetRoCacheE; rw [eval_liftExpr2, projVal_embedVal, projVal_roList]
  exact m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.prin_ok)
    (by simpa [eval_asSpkBundles, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.spk_ok)
    (by simpa [eval_asOpkEntries, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.opk_ok)
    (by simpa [Expr.eval, Env.get] using hRo)
    (by simpa [eval_asRootRoCache, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.root_ok))

private theorem m5StateInv_setRootRo {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ)
    (hM : M5StateInv (projVal authM5StateTy (mstE.eval ρ)))
    (hRt : ∀ kv ∈ rtE.eval ρ, Pair32Bytes32 kv.2) :
    M5StateInv (projVal authM5StateTy ((m5SetRootRoCacheE mstE rtE).eval ρ)) := by
  unfold m5SetRootRoCacheE; rw [eval_liftExpr2, projVal_embedVal, projVal_rtList]
  exact m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.prin_ok)
    (by simpa [eval_asSpkBundles, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.spk_ok)
    (by simpa [eval_asOpkEntries, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.opk_ok)
    (by simpa [eval_asRoCache, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.ro_ok)
    (by simpa [Expr.eval, Env.get] using hRt))

theorem GsuppOK.roM5Arm {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (Ans : AnsPred A.toIface) (checkAuth : Bool) (cap : ℕ) {S : Setup} {n : ℕ}
    (hn : authWireMin ≤ n) (sec : Bytes) (ht : ((authGame S).encQ (.roQuery sec)).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) (hSec : secE.eval ρ = sec)
    (hM : M5StateInv (projVal authM5StateTy (msE.eval ρ).1))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (msE.eval ρ).2) :
    GsuppOK A.toIface Ans (roM5ShadowArmC A checkAuth cap msE secE) ρ
      (fun r0 => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) r0.1)).length ≤ n ∧
        M5StateInv (projVal authM5StateTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) := by
  unfold roM5ShadowArmC
  refine GsuppOK.letC ?_
  have hStep : GsuppOK A.toIface Ans
      (.bind (roShadowStepC A cap (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
        (.ret (.pair (aDrKeyAtomicE (.fst .v0))
          (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1))))))))
      (.cons (msE.eval ρ, secE.eval ρ) ρ)
      (fun r0 => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) r0.1)).length ≤ n ∧
        M5StateInv (projVal authM5StateTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) := by
    obtain ⟨L, m, hBnd, hBoth⟩ := hAvl
    refine GsuppOK.bind
      (a := .prod (.prod (PB 32) (.prod (PB 32) (PB 32))) (.prod roListAtomicTy roAvlTy))
      (R := fun out => DrKeyBytes32 out.1 ∧
        (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (out.2.2, (msE.eval ρ).2.2)) ∧
        ∀ kv ∈ out.2.1, kv ∈ (m5RoCacheE (.fst (.fst .v0))).eval (.cons (msE.eval ρ, secE.eval ρ) ρ) ∨
          (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2)) ?_ (fun out ⟨hdk, hAvl', hList⟩ => ?_)
    · intro out hout
      obtain ⟨h1, h2, h3⟩ := roShadowStepC_preserves A Ans cap _ _ _ _ rfl
        (hBoth.1.mono (Nat.le_max_left L sec.length) le_rfl le_rfl)
        (by change (secE.eval ρ).length ≤ max L sec.length; rw [hSec]; exact Nat.le_max_right L sec.length) hout
      exact ⟨h1, ⟨max L sec.length, m + 1, _, h2,
        (hBoth.2.mono (Nat.le_max_left L sec.length) le_rfl le_rfl).mono le_rfl (Nat.le_succ m) (by omega)⟩, h3⟩
    · have hRo' : ∀ kv ∈ out.2.1, DrKeyBytes32 kv.2 := fun kv hkv => by
        rcases hList kv hkv with hmem | ⟨_, hd⟩
        · exact hM.1.ro_ok kv (by rwa [eval_m5RoCacheE] at hmem)
        · exact hd
      refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ ?_,
        m5StateInv_setRo _ _ _ hM hRo', hAvl'⟩
      unfold aDrKeyAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hdk
  cases checkAuth with
  | false => exact hStep
  | true =>
      exact GsuppOK.ite
        (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ trivial, hM, hAvl⟩)
        (fun _ => hStep)

theorem GsuppOK.roRootM5Arm {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (Ans : AnsPred A.toIface) (checkAuth : Bool) (cap : ℕ) {S : Setup} {n : ℕ}
    (hn : authWireMin ≤ n) (rk dh : Bytes) (ht : ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) (hInp : inpE.eval ρ = (rk, dh))
    (hM : M5StateInv (projVal authM5StateTy (msE.eval ρ).1))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (msE.eval ρ).2) :
    GsuppOK A.toIface Ans (roRootM5ShadowArmC A checkAuth cap msE inpE) ρ
      (fun r0 => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) r0.1)).length ≤ n ∧
        M5StateInv (projVal authM5StateTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) := by
  unfold roRootM5ShadowArmC
  refine GsuppOK.letC ?_
  have hStep : GsuppOK A.toIface Ans
      (.bind (roRootShadowStepC A cap (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0))
        (.ret (.pair (aRootKdfAtomicE (.fst .v0))
          (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0)))))))
      (.cons (msE.eval ρ, inpE.eval ρ) ρ)
      (fun r0 => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) r0.1)).length ≤ n ∧
        M5StateInv (projVal authM5StateTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) := by
    obtain ⟨L, m, hBnd, hBoth⟩ := hAvl
    let L1 := max L (max rk.length dh.length)
    refine GsuppOK.bind
      (a := .prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy))
      (R := fun out => Pair32Bytes32 out.1 ∧
        (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' ((msE.eval ρ).2.1, out.2.2)) ∧
        ∀ kv ∈ out.2.1, kv ∈ (m5RootRoCacheE (.fst (.fst .v0))).eval (.cons (msE.eval ρ, inpE.eval ρ) ρ) ∨
          (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2)) ?_ (fun out ⟨hkp, hAvl', hList⟩ => ?_)
    · intro out hout
      obtain ⟨h1, h2, h3⟩ := roRootShadowStepC_preserves A Ans cap _ _ _ _ rfl
        (hBoth.2.mono (Nat.le_max_left L _) le_rfl le_rfl)
        (by change (inpE.eval ρ).1.length ≤ L1 ∧ (inpE.eval ρ).2.length ≤ L1; rw [hInp]
            exact ⟨le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
                   le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩) hout
      exact ⟨h1, ⟨L1, m + 1, _,
        (hBoth.1.mono (Nat.le_max_left L _) le_rfl le_rfl).mono le_rfl (Nat.le_succ m) (by omega), h2⟩, h3⟩
    · have hRt' : ∀ kv ∈ out.2.1, Pair32Bytes32 kv.2 := fun kv hkv => by
        rcases hList kv hkv with hmem | ⟨_, hd⟩
        · exact hM.1.root_ok kv (by rwa [eval_m5RootRoCacheE] at hmem)
        · exact hd
      refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ ?_,
        m5StateInv_setRootRo _ _ _ hM hRt', hAvl'⟩
      unfold aRootKdfAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hkp
  cases checkAuth with
  | false => exact hStep
  | true =>
      exact GsuppOK.ite
        (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ trivial, hM, hAvl⟩)
        (fun _ => hStep)

theorem GsuppOK.syncM5ShadowResp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hM : M5StateInv (projVal authM5StateTy (rsmE.eval ρ).2))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ)) :
    GsuppOK I A (syncM5ShadowRespC (I := I) cap rsmE roBothE) ρ
      (fun out => out.1 = (rsmE.eval ρ).1 ∧ out.2.1 = (rsmE.eval ρ).2 ∧
        (∃ L m hBnd, RoBothAvlInv L m hBnd out.2.2)) := by
  unfold syncM5ShadowRespC
  refine GsuppOK.letC (GsuppOK.bind (GsuppOK.syncRoBoth _ _ _ _ hAvl
    (by rw [eval_m5RoCacheE]; exact hM.1.ro_ok)
    (by rw [eval_m5RootRoCacheE]; exact hM.1.root_ok))
    (fun both' hAvl' => GsuppOK.ret ⟨rfl, rfl, hAvl'⟩))

/-! ## §3. Shared M5 `LegWPH` Proofs: Base Arms, Send/Recv Prepare & Finish, & Caches -/

section SharedLegWPH

theorem legWP_bindV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {Q : a.denote → Prop} {P : b.denote → Prop}
    (hc : LegWPH c ρ Q) (hk : ∀ x, Q x → LegWPH (k .zero) (.cons x ρ) P) :
    LegWPH (bindV c k) ρ P :=
  LegWP.mono c hk hc

private theorem legWP_optIte {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (flag : Bool) (cond : Expr pqxdhOps Γ .bool) (cFail cBody : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env Γ) {P : t.denote → Prop}
    (hFail : cond.eval ρ = true → LegWPH cFail ρ P)
    (hBody : LegWPH cBody ρ P) :
    LegWPH ((if flag then fun body => .ite cond cFail body else id) cBody) ρ P := by
  cases flag
  · exact hBody
  · exact legWP_ite hFail (fun _ => hBody)

theorem legWP_m5InitPrin1KeyB (checkAuth : Bool) {S : Setup} {K : ℕ}
    (u : Fin S.N_id) (mst : authM5StateTy.denote) (hM : M5StateInv mst) :
    LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun u' =>
        m5InitPrin1KeyB checkAuth K m u')
      (.cons (mst, u.val) .nil) (fun rsm => RespFit (.initPrin u) rsm.1 ∧ M5StateInv rsm.2) := by
  refine legWP_letas mst rfl <| legWP_letas u.val rfl ?_
  unfold m5InitPrin1KeyB
  refine legWP_letas mst.1.1 (by simp) <| legWP_optIte checkAuth _ _ _ _ (fun _ => ⟨trivial, hM⟩) ?_
  refine legWP_ite (fun _ => ⟨trivial, hM⟩) fun _ =>
    legWP_sample fun s0 hs0 => legWP_query .x25519Base fun _ hik => ?_
  have hik32 := (honest_x25519Base hik).le
  refine ⟨⟨hik32, hik32⟩, m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e he => ?_) (by simpa [Env.get] using hM.1.spk_ok) (by simpa [Env.get] using hM.1.opk_ok)
    (by simpa [Env.get] using hM.1.ro_ok) (by simpa [Env.get] using hM.1.root_ok))⟩
  simp only [Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hs0.le, hik32, hs0.le, hik32⟩; exact hM.1.prin_ok e hm]

theorem legWP_m5CorruptB (checkAuth : Bool) {S : Setup} {K : ℕ}
    (u : Fin S.N_id) (mst : authM5StateTy.denote) (hM : M5StateInv mst) :
    LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun u' =>
        m5CorruptB checkAuth K m u')
      (.cons (mst, u.val) .nil) (fun rsm => RespFit (.corruptIK u) rsm.1 ∧ M5StateInv rsm.2) := by
  refine legWP_letas mst rfl <| legWP_letas u.val rfl ?_
  unfold m5CorruptB
  refine legWP_letas mst.1.1 (by simp) <| legWP_optIte checkAuth _ _ _ _ (fun _ => ⟨trivial, hM⟩) ?_
  refine legWP_caseOptV (fun _ => ⟨trivial, hM⟩) fun e hf => ?_
  have heOK := hM.1.prin_ok e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine ⟨⟨heOK.1, heOK.2.2.1⟩, m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e' he' => ?_) (by simpa [Env.get] using hM.1.spk_ok) (by simpa [Env.get] using hM.1.opk_ok)
    (by simpa [Env.get] using hM.1.ro_ok) (by simpa [Env.get] using hM.1.root_ok))⟩
  simp only [eMap, Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he'
  obtain ⟨e0, he0, rfl⟩ := he'; have h0 := hM.1.prin_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0

theorem legWP_m5GenSpkB (checkAuth : Bool) {S : Setup} {K : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) (mst : authM5StateTy.denote) (hM : M5StateInv mst) :
    LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun x =>
        m5GenSpkB checkAuth K m x)
      (.cons (mst, (u.val, j.val)) .nil) (fun rsm => RespFit (.genSPK u j) rsm.1 ∧ M5StateInv rsm.2) := by
  refine legWP_letas mst rfl <| legWP_letas (u.val, j.val) rfl ?_
  unfold m5GenSpkB
  refine legWP_letas mst.1.1 (by simp) <| legWP_optIte checkAuth _ _ _ _ (fun _ => ⟨trivial, hM⟩) ?_
  refine legWP_ite (fun _ => ⟨trivial, hM⟩) fun _ =>
    legWP_caseOptV (fun _ => ⟨trivial, hM⟩) fun uE hf => ?_
  have huOK := hM.1.prin_ok uE (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine legWP_sample fun _ hspkSk => legWP_query .x25519Base fun _ hspkPk =>
    legWP_sample fun _ _ => legWP_query (.sigSign 33) fun _ hsig1 =>
    legWP_sample fun _ _ => legWP_query .kemKeyGen fun _ hkp =>
    legWP_sample fun _ _ => legWP_query (.sigSign 1569) fun _ hsig2 => ?_
  have hp1 := (honest_x25519Base hspkPk).le; have hs1 := (honest_sigSign hsig1).le
  have hkp' := honest_kemKeyGen hkp; have hs2 := (honest_sigSign hsig2).le
  refine ⟨?_, m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Env.get] using hM.1.prin_ok) (fun e he => ?_) (by simpa [Env.get] using hM.1.opk_ok)
    (by simpa [Env.get] using hM.1.ro_ok) (by simpa [Env.get] using hM.1.root_ok))⟩
  · dsimp only [RespFit, authRdec, RespFitR, buMk, bundleOfV, Expr.eval, Env.get]
    exact ⟨huOK.2.1, hp1, hs1, fun _ hp => by simp [Expr.eval] at hp, hkp'.1.le, hs2⟩
  · simp only [Expr.eval, eval_asSpkBundles, eval_v_step, eval_v_refl, Env.get] at he
    rcases List.mem_cons.mp he with rfl | hm <;>
      [exact ⟨hspkSk.le, hp1, hs1, hkp'.2.le, hkp'.1.le, hs2⟩; exact hM.1.spk_ok e hm]

theorem legWP_m5GenOpkB (checkAuth : Bool) {S : Setup} {K : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (mst : authM5StateTy.denote) (hM : M5StateInv mst) :
    LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun x =>
        m5GenOpkB checkAuth K m x)
      (.cons (mst, (u.val, (j.val, o.val))) .nil) (fun rsm => RespFit (.genOPK u j o) rsm.1 ∧ M5StateInv rsm.2) := by
  refine legWP_letas mst rfl <| legWP_letas (u.val, (j.val, o.val)) rfl ?_
  unfold m5GenOpkB
  refine legWP_letas mst.1.1 (by simp) <| legWP_optIte checkAuth _ _ _ _ (fun _ => ⟨trivial, hM⟩) ?_
  refine legWP_ite (fun _ => ⟨trivial, hM⟩) fun _ =>
    legWP_sample fun _ hsk => legWP_query .x25519Base fun _ hpk => ?_
  have hpk32 := (honest_x25519Base hpk).le
  refine ⟨hpk32, m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Env.get] using hM.1.prin_ok) (by simpa [Env.get] using hM.1.spk_ok) (fun e he => ?_)
    (by simpa [Env.get] using hM.1.ro_ok) (by simpa [Env.get] using hM.1.root_ok))⟩
  simp only [Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hsk.le, hpk32⟩; exact hM.1.opk_ok e hm]

theorem legWP_m5RegisterB (checkAuth : Bool) {S : Setup}
    (sk : Bytes) (mst : authM5StateTy.denote) (hM : M5StateInv mst) :
    LegWPH (letV (.fst (.var .zero)) fun m => letV (.snd (.var (.succ .zero))) fun sk' =>
        m5RegisterB checkAuth m sk')
      (.cons (mst, sk) .nil) (fun rsm => RespFit (S := S) (.registerKey sk) rsm.1 ∧ M5StateInv rsm.2) := by
  refine legWP_letas mst rfl <| legWP_letas sk rfl ?_
  unfold m5RegisterB
  refine legWP_letas mst.1.1 (by simp) <| legWP_optIte checkAuth _ _ _ _ (fun _ => ⟨trivial, hM⟩) ?_
  exact legWP_ite (fun _ => ⟨trivial, hM⟩) fun _ =>
    legWP_query .x25519Base fun _ hpk => legWP_query .pow8 fun _ _ =>
      ⟨(honest_x25519Base hpk).le, m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa [Env.get] using hM.1.prin_ok) (by simpa [Env.get] using hM.1.spk_ok)
        (by simpa [Env.get] using hM.1.opk_ok) (by simpa [Env.get] using hM.1.ro_ok)
        (by simpa [Env.get] using hM.1.root_ok))⟩

/-- Invariant on `preparedM5SendTy.denote` established by `prepareAuthM5SendHC`. -/
@[expose] def PreparedM5SendOK {S : Setup} (q : AuthQuery S) (p : preparedM5SendTy.denote) : Prop :=
  let uE := p.2.1
  let m01 := p.2.2.2.2.2.1
  let keys7 := p.2.2.2.2.2.2.1
  let drKey := p.2.2.2.2.2.2.2.1
  let rkCk := p.2.2.2.2.2.2.2.2.1
  let msgPlain := p.2.2.2.2.2.2.2.2.2.1
  let caches := p.2.2.2.2.2.2.2.2.2.2
  ((∃ u i bu, q = .sendOPK u i bu m01.1 m01.2) ∨ (∃ u i bu, q = .sendNoOPK u i bu m01.1 m01.2)) ∧
  m01.1.length = m01.2.length ∧ msgPlain.length = m01.1.length ∧
  uE.2.1.length ≤ 32 ∧ keys7.2.1.length ≤ 32 ∧ keys7.2.2.2.1.length ≤ 1568 ∧
  keys7.2.2.2.2.2.1.length ≤ 32 ∧ keys7.2.2.2.2.2.2.length ≤ 32 ∧
  DrKeyBytes32 drKey ∧ rkCk.1.length ≤ 32 ∧
  (∀ e ∈ caches.1, DrKeyBytes32 e.2) ∧ (∀ e ∈ caches.2, Pair32Bytes32 e.2)

theorem m5StateInv_persistPreparedSend {S : Setup} {Γ : List (Ty pqSig)}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) (ρ : Env Γ)
    {q : AuthQuery S} (hM : M5StateInv (mst.eval ρ)) (hp : PreparedM5SendOK q (p.eval ρ)) :
    M5StateInv ((m5PersistPreparedSendE mst p).eval ρ) := by
  unfold m5PersistPreparedSendE
  exact m5StateInv_setBase _ _ _ hM.2 (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [eval_asPrincipals, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.prin_ok)
    (by simpa [eval_asSpkBundles, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.spk_ok)
    (by simpa [eval_asOpkEntries, m5Base, ahsBase, m5Hyb, Expr.eval, Env.get] using hM.1.opk_ok)
    (by simpa [Expr.eval, Env.get] using hp.2.2.2.2.2.2.2.2.2.2.1)
    (by simpa [Expr.eval, Env.get] using hp.2.2.2.2.2.2.2.2.2.2.2))

set_option linter.unusedSimpArgs false in
theorem legWP_prepareAuthM5SendHC (checkAuth : Bool) {S : Setup} {K_on K_ro : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env Δ) (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu ((v x).eval ρ).2.2.2.1 ((v x).eval ρ).2.2.2.2) ∨
          (∃ u i bu, q = .sendNoOPK u i bu ((v x).eval ρ).2.2.2.1 ((v x).eval ρ).2.2.2.2))
    (hM : M5StateInv ((v mst).eval ρ))
    {P : Option preparedM5SendTy.denote → Prop}
    (hNone : P none) (hSome : ∀ p, PreparedM5SendOK q p → P (some p)) :
    LegWPH (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x) ρ P := by
  unfold prepareAuthM5SendHC
  set mst0 := (v mst).eval ρ; set x0 := (v x).eval ρ
  refine legWP_letU fun idAead => legWP_letas mst0.1.1 (by simp [mst0, m5Base]) <|
    legWP_optIte checkAuth _ _ _ _ (fun _ => hNone) ?_
  refine legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas x0.2.2.2.1 (by simp [x0, Expr.eval, Env.get]) <|
    legWP_letas x0.2.2.2.2 (by simp [x0, Expr.eval, Env.get]) <|
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun hneLen => ?_
  have hmEq : x0.2.2.2.1.length = x0.2.2.2.2.length := by
    simpa [Expr.eval, Env.get, beq_iff_eq] using hneLen
  refine legWP_ite (fun _ => hNone) fun _ => legWP_caseOptV (fun _ => hNone) fun uPair huf => ?_
  have huOK := hM.1.prin_ok uPair (List.mem_of_mem_take (List.mem_of_find?_eq_some huf))
  refine legWP_letas uPair.2 rfl <| legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
    legWP_ite (fun _ => hNone) fun _ => legWP_letE fun msgPlain hmp => ?_
  have hmpEq : msgPlain.length = x0.2.2.2.1.length := by
    rw [hmp]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; split_ifs <;> omega
  refine legWP_bindV_triv _ fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_sample fun _ _ => legWP_sample fun _ _ => legWP_sample fun _ _ =>
    legWP_sample fun spqrCoins hSpqr => legWP_bindV_triv _ fun _ =>
    legWP_query (.sigVerify 33) fun _ _ => legWP_query (.sigVerify 1569) fun _ _ =>
    legWP_ite (fun _ => hNone) fun _ => legWP_query .kemEncaps fun _ henc =>
    legWP_caseOptV (fun _ => hNone) fun sc hsc0 => ?_
  have hsc := honest_kemEncaps henc hsc0
  refine legWP_letas sc.1 rfl <| legWP_letas sc.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_query .x25519Base fun ekAPk hek => legWP_bindV_triv _ fun _ => legWP_bindV_triv _ fun _ =>
    legWP_letU fun _ => legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
    legWP_query .x25519 fun _ _ => legWP_bindV_triv _ fun _ => legWP_letU fun _ => ?_
  have hek32 := (honest_x25519Base hek).le
  have hret : ∀ {Γ' : List (Ty pqSig)} {a : Ty pqSig} {e : Expr pqxdhOps Γ' a} {ρ' : Env Γ'}
      {Q : a.denote → Prop}, Q (e.eval ρ') → LegWPH (.ret e) ρ' Q := fun h => h
  refine legWP_bindV _ _ _
    (Q := fun (drPair : drKeyTy.denote × _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy.denote) =>
      DrKeyBytes32 drPair.1 ∧ ∀ e ∈ drPair.2, DrKeyBytes32 e.2)
    (legWP_ite
      (fun _ => legWP_sample fun dk hdk => hret ⟨drKey32_to_bytes32 hdk,
        by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM.1.ro_ok⟩)
      (fun _ => legWP_hkdfRoC_bytes
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hM.1.ro_ok) fun drOut h => h))
    fun drPair ⟨hdk, hroC'⟩ => ?_
  refine legWP_query .x25519Base fun ephAPk heph => legWP_query .x25519 fun _ _ => ?_
  have heph32 := (honest_x25519Base heph).le
  refine legWP_bindV _ _ _
    (Q := fun (rkPair : (Bytes × Bytes) × _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy.denote) =>
      rkPair.1.1.length ≤ 32 ∧ ∀ e ∈ rkPair.2, Pair32Bytes32 e.2)
    (legWP_ite
      (fun _ => legWP_sample fun r hr => legWP_sample fun _ _ => hret ⟨hr.le,
        by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM.1.root_ok⟩)
      (fun _ => legWP_rootRoC_bytes
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hM.1.root_ok) fun rkOut h => h))
    fun rkPair ⟨hrk1, hrtC'⟩ => ?_
  apply hSome
  dsimp only [PreparedM5SendOK, Expr.eval]
  simp only [eval_v_step, eval_v_refl, Env.get]
  exact ⟨hq, hmEq, hmpEq, huOK.2.1, hek32, hsc.2.le, heph32, hSpqr.le, hdk, hrk1, hroC', hrtC'⟩

private theorem eval_finishAuthM5SendNoPE_ok {S : Setup} {Γ : List (Ty pqSig)}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) (ρ : Env Γ) (q : AuthQuery S)
    (hp : PreparedM5SendOK q (p.eval ρ)) (hM : M5StateInv (mst.eval ρ))
    (hCk11 : (ck1_1.eval ρ).length ≤ 32)
    (hPq : (pqMsg.eval ρ).length ≤ 8192)
    (hCtLe : (aeadCt.eval ρ).length ≤ (p.eval ρ).2.2.2.2.2.1.1.length + 24) :
    let rsm := (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.finishAuthM5SendNoPE
      p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval ρ
    RespFit q rsm.1 ∧ M5StateInv rsm.2 := by
  obtain ⟨hq, hmEq, _, hikA, hekA, hkemCt, hephA, _, hdk, hrk1, hroC', hrtC'⟩ := hp
  generalize hp0 : p.eval ρ = p0 at hq hmEq hikA hekA hkemCt hephA hdk hrk1 hroC' hrtC' hCtLe
  generalize hm0 : mst.eval ρ = m0 at hM
  generalize hms0 : mkSeed.eval ρ = ms0
  generalize hc10 : ck1_1.eval ρ = c10 at hCk11
  generalize hsalt0 : spqrSalt?.eval ρ = salt0
  generalize hpq0 : pqMsg.eval ρ = pq0 at hPq
  generalize hmk0 : mk.eval ρ = mk0
  generalize had0 : ad.eval ρ = ad0
  generalize hct0 : aeadCt.eval ρ = ct0 at hCtLe
  generalize hmp0 : msgPlain.eval ρ = mp0
  dsimp only
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.finishAuthM5SendNoPE
  simp only [
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5Hyb,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5Upd,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5Irc,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5Mkc,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsSid,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsUEntry,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsPeer?,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsFlags,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsIsFresh,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsIsIdeal,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsSpkHon,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsOpkHon,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsPqspkHon,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsBundle,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsM01,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsKeys7,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsEkASk,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsEkAPk,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsSs,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsKemCt,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsEphASk,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsEphAPk,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsDrKey,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRk1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsCk1_0,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRkCk,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRoCache,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRootRoCache,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsCaches,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pmMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.seMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optFst,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedSendSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedKyberTriples,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentNoOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdNoOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asAdvKeys,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.step_wk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl_wk,
    Expr.eval, Env.get, hp0, hm0, hms0, hc10, hsalt0, hpq0, hmk0, had0, hct0, hmp0]
  refine ⟨?_, ⟨⟨hM.1.prin_ok, hM.1.spk_ok, hM.1.opk_ok, hroC', hrtC'⟩, hM.2⟩⟩
  rcases hq with ⟨u, i, bu', rfl⟩ | ⟨u, i, bu', rfl⟩ <;>
  · cases p0.2.2.1 with
    | none =>
        cases p0.2.2.2.2.1.2.2.2.2.1 <;>
        · dsimp only [RespFit, authRdec, RespFitR, Option.isSome, ↓reduceIte]
          exact ⟨hmEq, hdk.1, hdk.2.1, hdk.2.2, hrk1, hCk11, hikA, hekA, hkemCt, hephA, hPq, hCtLe⟩
    | some _ =>
        cases p0.2.2.2.2.1.2.2.2.2.1 <;>
        · dsimp only [RespFit, authRdec, RespFitR, Option.isSome, ↓reduceIte]
          exact ⟨hmEq, hikA, hekA, hkemCt, hephA, hPq, hCtLe⟩

set_option linter.unusedSimpArgs false in
theorem legWP_finishAuthM5SendNoPHC {S : Setup} {Γ : List (Ty pqSig)}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) (sh : Expr pqxdhOps Γ idealShadowTy)
    (ρ : Env Γ) (q : AuthQuery S)
    (hp : PreparedM5SendOK q (p.eval ρ)) (hM : M5StateInv (mst.eval ρ))
    (hSh : M5ShadowInv (sh.eval ρ))
    (hCk11 : (ck1_1.eval ρ).length ≤ 32)
    (hPq : (pqMsg.eval ρ).length ≤ 8192)
    (hCtLe : (aeadCt.eval ρ).length ≤ (p.eval ρ).2.2.2.2.2.1.1.length + 24)
    (hCtGe : (msgPlain.eval ρ).length ≤ (aeadCt.eval ρ).length)
    {P : (RSM5.denote × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1 ∧ M5StateInv out.1.2 ∧ M5ShadowInv out.2 → P out) :
    LegWPH (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh) ρ P := by
  have hpOrig := hp
  obtain ⟨_, _, _, _, _, _, _, _, hdk, hrk1, _, _⟩ := hp
  unfold finishAuthM5SendNoPHC
  set p0 := p.eval ρ; set m0 := mst.eval ρ; set sh0 := sh.eval ρ
  set ms0 := mkSeed.eval ρ; set c10 := ck1_1.eval ρ; set salt0 := spqrSalt?.eval ρ
  set pq0 := pqMsg.eval ρ; set mk0 := mk.eval ρ; set ad0 := ad.eval ρ
  set ct0 := aeadCt.eval ρ; set mp0 := msgPlain.eval ρ
  refine legWP_letas (p0, (m0, (sh0, (ms0, (c10, (salt0, (pq0, (mk0, (ad0, (ct0, mp0)))))))))) rfl <|
    legWP_letas p0 rfl <| legWP_letas m0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas sh0 (by simp [Expr.eval, Env.get]) <| legWP_letas ms0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas c10 (by simp [Expr.eval, Env.get]) <| legWP_letas salt0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas pq0 (by simp [Expr.eval, Env.get]) <| legWP_letas mk0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas ad0 (by simp [Expr.eval, Env.get]) <| legWP_letas ct0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas mp0 (by simp [Expr.eval, Env.get]) <| legWP_letE fun rsm hrsm => ?_
  have hRsm : RespFit q rsm.1 ∧ M5StateInv rsm.2 := by
    rw [hrsm]
    exact eval_finishAuthM5SendNoPE_ok _ _ _ _ _ _ _ _ _ _ _ q
      (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpOrig)
      (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
      (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCk11)
      (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hPq)
      (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtLe)
  refine legWP_ite (fun _ => ?_) (fun _ => hOut (rsm, sh0) ⟨hRsm.1, hRsm.2, hSh⟩)
  refine legWP_letU fun _ => legWP_query .pow8 fun _ _ => legWP_query .pow8 fun _ _ =>
    legWP_bindV_triv _ fun _ => legWP_letE fun iasE hiasE => ?_
  refine hOut _ ⟨hRsm.1, hRsm.2, fun e he => ?_⟩
  simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hmem
  · rw [hiasE]
    dsimp only [iasDrKeyV, iasRk1V, iasCk11V, iasMsgPlainV, iasAeadCtV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsDrKey,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRk1,
      Expr.eval, v, Ext.wk, Env.get]
    exact ⟨hdk, hrk1, hCk11, hCtGe⟩
  · exact hSh e hmem

theorem legWP_sampleCkSendKC {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env Δ) (hChal : ((v chalP).eval ρ).1.length ≤ 32 ∧ ((v chalP).eval ρ).2.length ≤ 32)
    {P : (Bytes × Bytes) → Prop} (hP : ∀ ck : Bytes × Bytes, ck.1.length ≤ 32 ∧ ck.2.length ≤ 32 → P ck) :
    LegWPH (sampleCkSendKC idx sc chalP p) ρ P := by
  unfold sampleCkSendKC
  refine legWP_ite (fun _ => legWP_ite
    (fun _ => legWP_sample fun m hm => legWP_sample fun c hc => hP (m, c) ⟨hm.le, hc.le⟩)
    (fun _ => legWP_ite (fun _ => hP _ hChal)
      (fun _ => legWP_query .chainKdfSeed fun m hm => legWP_query .chainKdfNext fun c hc =>
        hP (m, c) ⟨(honest_chainKdfSeed hm).le, (honest_chainKdfNext hc).le⟩)))
    (fun _ => legWP_query .chainKdfSeed fun m hm => legWP_query .chainKdfNext fun c hc =>
      hP (m, c) ⟨(honest_chainKdfSeed hm).le, (honest_chainKdfNext hc).le⟩)

theorem legWP_sampleCkG3_7KC {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (isIdeal : Var Γ₁ .bool) (ck1_0 : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    {P : (Bytes × Bytes) → Prop} (hP : ∀ ck : Bytes × Bytes, ck.1.length ≤ 32 ∧ ck.2.length ≤ 32 → P ck) :
    LegWPH (sampleCkG3_7KC isIdeal ck1_0) ρ P := by
  unfold sampleCkG3_7KC
  exact legWP_ite
    (fun _ => legWP_sample fun m hm => legWP_sample fun c hc => hP (m, c) ⟨hm.le, hc.le⟩)
    (fun _ => legWP_query .chainKdfSeed fun m hm => legWP_query .chainKdfNext fun c hc =>
      hP (m, c) ⟨(honest_chainKdfSeed hm).le, (honest_chainKdfNext hc).le⟩)

set_option linter.unusedSimpArgs false in
theorem legWP_finishPreparedSendCkHC {S : Setup} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (p : Var Γ₁ preparedM5SendTy) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst : Var Γ₃ authM5StateTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env Δ) (q : AuthQuery S)
    (hp : PreparedM5SendOK q ((v p).eval ρ))
    (hCk : ((v ckPair).eval ρ).1.length ≤ 32 ∧ ((v ckPair).eval ρ).2.length ≤ 32)
    (hM : M5StateInv ((v mst).eval ρ)) (hSh : M5ShadowInv ((v sh).eval ρ))
    {P : (RSM5.denote × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1 ∧ M5StateInv out.1.2 ∧ M5ShadowInv out.2 → P out) :
    LegWPH (finishPreparedSendCkHC p ckPair mst sh) ρ P := by
  unfold finishPreparedSendCkHC
  refine legWP_query (.spqrInitSend 1024 _) fun _ hsp =>
    legWP_caseOptV
      (fun _ => hOut _ ⟨trivial, m5StateInv_persistPreparedSend _ _ _ hM hp, hSh⟩)
      fun sp hsp0 => ?_
  have hpq : sp.2.2.length ≤ 8192 :=
    honest_spqrInitSend hsp hp.2.2.2.2.2.2.2.2.1.2.2 hp.2.2.2.2.2.2.2.1 hsp0
  refine legWP_letas sp.2.1 rfl <|
    legWP_letas sp.2.2 (by simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get]) <|
    legWP_query (.deriveMsgKeys 32) fun _ _ => legWP_letU fun _ =>
    legWP_query (.aeadEnc 8318 _ _) fun aeadCt hct => ?_
  have hCtLe : aeadCt.length ≤ ((v p).eval ρ).2.2.2.2.2.1.1.length + 24 := by
    have h0 := honest_aeadEnc hct
    simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get, hp.2.2.1] using h0
  have hCtGe : ((v p).eval ρ).2.2.2.2.2.2.2.2.2.1.length ≤ aeadCt.length := by
    have h0 := honest_aeadEnc_len_ge hct
    simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using h0
  exact legWP_finishAuthM5SendNoPHC _ _ _ _ _ _ _ _ _ _ _ _ q
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCk.2)
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpq)
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtLe)
    (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtGe)
    hOut

private theorem eval_catB_loc {Γ : List (Ty pqSig)} {m n : ℕ+}
    (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) (ρ : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB m n a b).eval ρ = a.eval ρ ++ b.eval ρ := rfl

private theorem eval_takeKB_loc {Γ : List (Ty pqSig)} {w k : ℕ+}
    (x : Expr pqxdhOps Γ (B w)) (ρ : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB w k x).eval ρ = (x.eval ρ).take k.1 := rfl

private theorem eval_takeB_loc {Γ : List (Ty pqSig)} {w : ℕ+}
    (n : Expr pqxdhOps Γ .nat) (x : Expr pqxdhOps Γ (B w)) (ρ : Env Γ) :
    (Expr.op (O := pqxdhOps) (Sum.inl (.take w)) (.pair n x)).eval ρ = (x.eval ρ).take (n.eval ρ) := rfl

private theorem eval_bytesLen_loc {Γ : List (Ty pqSig)} {w : ℕ+}
    (x : Expr pqxdhOps Γ (B w)) (ρ : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen w x).eval ρ = (x.eval ρ).length := rfl

private theorem eval_bytesBeq_loc {Γ : List (Ty pqSig)} {w : ℕ+}
    (a b : Expr pqxdhOps Γ (B w)) (ρ : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq w a b).eval ρ = (a.eval ρ == b.eval ρ) := rfl

set_option linter.unusedSimpArgs false in
theorem legWP_finishUnifSendHC {S : Setup} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env Δ) (q : AuthQuery S)
    (hp : PreparedM5SendOK q ((v p).eval ρ))
    (hM : M5StateInv ((v mst).eval ρ)) (hSh : M5ShadowInv ((v sh).eval ρ))
    {P : ((RSM5.denote × List Bytes) × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1.1 ∧ M5StateInv out.1.1.2 ∧ M5ShadowInv out.2 → P out) :
    LegWPH (finishUnifSendHC p mst nonB2 sh) ρ P := by
  unfold finishUnifSendHC
  refine legWP_letU fun _ => ?_
  have hret : ∀ {Γ' : List (Ty pqSig)} {a : Ty pqSig} {e : Expr pqxdhOps Γ' a} {ρ' : Env Γ'}
      {Q : a.denote → Prop}, Q (e.eval ρ') → LegWPH (.ret e) ρ' Q := fun h => h
  refine legWP_bindV _ _ _
    (Q := fun (ckP : Bytes × Bytes) => ckP.1.length ≤ 32 ∧ ckP.2.length ≤ 32)
    (legWP_ite
      (fun _ => legWP_sample fun m hm => legWP_sample fun c hc => hret ⟨hm.le, hc.le⟩)
      (fun _ => legWP_query .chainKdfSeed fun m hm => legWP_query .chainKdfNext fun c hc =>
        hret ⟨(honest_chainKdfSeed hm).le, (honest_chainKdfNext hc).le⟩))
    fun ckP hCk => ?_
  refine legWP_query (.spqrInitSend 32 _) fun _ hsp =>
    legWP_caseOptV
      (fun _ => hOut _ ⟨trivial, m5StateInv_persistPreparedSend _ _ _ hM hp, hSh⟩)
      fun sp hsp0 => ?_
  have hpq : sp.2.2.length ≤ 8192 :=
    honest_spqrInitSend hsp hp.2.2.2.2.2.2.2.2.1.2.2 hp.2.2.2.2.2.2.2.1 hsp0
  refine legWP_letU fun _ => legWP_ite (fun _ => ?_) (fun _ => ?_)
  · refine legWP_sample fun _ _ => legWP_query (.aeadEnc 8318 _ _) fun ct0 hct0 =>
      legWP_sample fun t ht => legWP_letE fun aeadCt haead => ?_
    have hct0Le : ct0.length ≤ ((v p).eval ρ).2.2.2.2.2.1.1.length + 24 := by
      have h0 := honest_aeadEnc hct0
      simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get, hp.2.2.1] using h0
    have hct0Ge : ((v p).eval ρ).2.2.2.2.2.2.2.2.2.1.length ≤ ct0.length := by
      have h0 := honest_aeadEnc_len_ge hct0
      simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using h0
    have haeadLen : aeadCt.length = (ct0.length - 8) + 8 := by
      have haeadEq : aeadCt = ct0.take (ct0.length - 8) ++ t.take 8 := haead
      rw [haeadEq, List.length_append, List.length_take, List.length_take]
      have ht32 : t.length = 32 := ht
      omega
    have hCtLe : aeadCt.length ≤ ((v p).eval ρ).2.2.2.2.2.1.1.length + 24 := by omega
    have hCtGe : ((v p).eval ρ).2.2.2.2.2.2.2.2.2.1.length ≤ aeadCt.length := by omega
    exact legWP_bindV _ _ _
      (legWP_finishAuthM5SendNoPHC _ _ _ _ _ _ _ _ _ _ _ _ q
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCk.2)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpq)
        (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hCtLe)
        (by dsimp only [v, Ext.wk, Expr.eval, Env.get]; exact hCtGe)
        fun out h => h)
      fun rsh hrsh => hOut _ hrsh
  · refine legWP_query (.deriveMsgKeys 32) fun _ _ =>
      legWP_query (.aeadEnc 8318 _ _) fun ct hct => ?_
    have hCtLe : ct.length ≤ ((v p).eval ρ).2.2.2.2.2.1.1.length + 24 := by
      have h0 := honest_aeadEnc hct
      simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get, hp.2.2.1] using h0
    have hCtGe : ((v p).eval ρ).2.2.2.2.2.2.2.2.2.1.length ≤ ct.length := by
      have h0 := honest_aeadEnc_len_ge hct
      simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using h0
    exact legWP_bindV _ _ _
      (legWP_finishAuthM5SendNoPHC _ _ _ _ _ _ _ _ _ _ _ _ q
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hp)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hM)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hSh)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCk.2)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hpq)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtLe)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtGe)
        fun out h => h)
      fun rsh hrsh => hOut _ hrsh

/-- Invariant on `preparedM5RecvTy.denote` established by `prepareAuthM5RecvHC`. -/
@[expose] def PreparedM5RecvOK (msg0 : PreKeyMsg) (p : preparedM5RecvTy.denote) : Prop :=
  msg0.hdr.kemCt.length = kyberCtLen ∧
  p.2.2.2.2.2.2.1 = preKeyMsgV msg0 ∧
  CkBaseInv p.2.2.2.2.2.2.2.2.2.2.1.1 ∧
  (∀ s, p.2.2.2.2.2.2.2.2.1 = some s →
    DrKeyBytes32 (iasDrKeyV s) ∧ (iasRk1V s).length ≤ 32 ∧
    (iasCk11V s).length ≤ 32 ∧ (iasMsgPlainV s).length ≤ (iasAeadCtV s).length) ∧
  (match p.2.2.2.2.2.2.2.2.2.2.2 with
    | .inl opkT => CkBaseInv opkT.2.2.2.2.2.2.1
    | .inr noOpkT => CkBaseInv noOpkT.2.2.2.2.2.1)

set_option linter.unusedSimpArgs false in
theorem legWP_prepareAuthM5RecvHC (checkAuth : Bool) {S : Setup} {K_on : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (msg0 : PreKeyMsg) (hMsg : ((v x).eval ρ).2.2.2 = preKeyMsgV msg0)
    (hM : M5StateInv ((v mst).eval ρ)) (hSh : M5ShadowInv ((v sh).eval ρ))
    {P : Option preparedM5RecvTy.denote → Prop}
    (hNone : P none) (hSome : ∀ p, PreparedM5RecvOK msg0 p → P (some p)) :
    LegWPH (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh) ρ P := by
  unfold prepareAuthM5RecvHC
  set mst0 := (v mst).eval ρ
  refine legWP_letas mst0.1 (by simp [mst0]) <| legWP_letas mst0.1.1 (by simp [mst0]) <|
    legWP_optIte checkAuth _ _ _ _ (fun _ => hNone) ?_
  refine legWP_letas (preKeyMsgV msg0) (by simpa [Expr.eval, Env.get] using hMsg) <|
    legWP_letas (preKeyMsgV msg0).1 (by simp [Env.get]) <|
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_bindV_triv _ fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_caseOptV (fun _ => hNone) fun _ _ => legWP_caseOptV (fun _ => hNone) fun _ _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => ?_
  cases opk with
  | true =>
      simp only [↓reduceIte]
      refine legWP_caseOptV (fun _ => hNone) fun _ _ => legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ =>
        legWP_query .isCanonical fun _ _ => legWP_query .isCanonical fun _ _ =>
        legWP_ite (fun _ => hNone) fun _ => legWP_query .kemDecaps fun _ hdec =>
        legWP_caseOptV (fun _ => hNone) fun _ hss => ?_
      have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
        have h0 := honest_kemDecaps hdec hss; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
      refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
        legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
        legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
        legWP_letU fun _ => legWP_query .x25519 fun _ _ => legWP_bindV_triv _ fun _ => ?_
      have hBaseD : CkBaseInv hstDec.1 := by
        rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simpa [Env.get] using hM.1)
      (iterate 5 (apply legWP_letU; intro _))
      refine ⟨fun _ _ => legWP_triv_true _ _, ?_, fun m2 hm2 => ?_⟩
      · refine legWP_letas none rfl <| legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
          legWP_letE fun fTag hft => ?_
        apply hSome; dsimp only [PreparedM5RecvOK, Expr.eval]
        simp only [eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, trivial, hBaseD, (fun _ hs => nomatch hs), ?_⟩
        rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
      · simp only [eval_v_step, eval_v_refl] at hm2; have hmOK := hSh m2 hm2
        refine legWP_letas (some m2.1) rfl <| legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
          legWP_letE fun fTag hft => ?_
        apply hSome; dsimp only [PreparedM5RecvOK, Expr.eval]
        simp only [eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, trivial, hBaseD, fun _ hs => ?_, ?_⟩
        · cases Option.some.inj hs; exact hmOK
        · rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine legWP_query .isCanonical fun _ _ => legWP_query .isCanonical fun _ _ =>
        legWP_ite (fun _ => hNone) fun _ => legWP_query .kemDecaps fun _ hdec =>
        legWP_caseOptV (fun _ => hNone) fun _ hss => ?_
      have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
        have h0 := honest_kemDecaps hdec hss; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
      refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
        legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
        legWP_query .x25519 fun _ _ => legWP_letU fun _ =>
        legWP_query .x25519 fun _ _ => legWP_bindV_triv _ fun _ => ?_
      have hBaseD : CkBaseInv hstDec.1 := by
        rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simpa [Env.get] using hM.1)
      (iterate 5 (apply legWP_letU; intro _))
      refine ⟨fun _ _ => legWP_triv_true _ _, ?_, fun m2 hm2 => ?_⟩
      · refine legWP_letas none rfl <| legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
          legWP_letE fun fTag hft => ?_
        apply hSome; dsimp only [PreparedM5RecvOK, Expr.eval]
        simp only [eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, trivial, hBaseD, (fun _ hs => nomatch hs), ?_⟩
        rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
      · simp only [eval_v_step, eval_v_refl] at hm2; have hmOK := hSh m2 hm2
        refine legWP_letas (some m2.1) rfl <| legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
          legWP_letE fun fTag hft => ?_
        apply hSome; dsimp only [PreparedM5RecvOK, Expr.eval]
        simp only [eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, trivial, hBaseD, fun _ hs => ?_, ?_⟩
        · cases Option.some.inj hs; exact hmOK
        · rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD

/-- Invariant on `m5RecvSchedResTy.denote` passed to `finishAuthM5RecvKC`. -/
@[expose] def M5SchedResOK {S : Setup} (q : AuthQuery S) (sr : m5RecvSchedResTy.denote) : Prop :=
  (∀ drKey rk1 ck11 pt, sr.1 = some (drKey, rk1, ck11, pt) →
    RespFit q ((aRecvUnfresh (.var .zero) (.var (.succ .zero))
      (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
      (.cons drKey (.cons rk1 (.cons ck11 (.cons pt .nil)))))) ∧
  (∀ e ∈ sr.2.1, DrKeyBytes32 e.2) ∧
  (∀ e ∈ sr.2.2.1, Pair32Bytes32 e.2) ∧
  (∀ e ∈ sr.2.2.2.1, Pair32Bytes32 e.2)

private theorem legWP_evalIdealRootCacheKC {K_on : ℕ} {Γ : List (Ty pqSig)}
    (irc : Expr pqxdhOps Γ idealRootCacheTy)
    (sid : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (hIrc : ∀ e ∈ irc.eval ρ, Pair32Bytes32 e.2)
    {P : ((Bytes × Bytes) × idealRootCacheTy.denote) → Prop}
    (hOut : ∀ out, Pair32Bytes32 out.1 ∧ (∀ e ∈ out.2, Pair32Bytes32 e.2) → P out) :
    LegWPH (evalIdealRootCacheKC K_on irc sid dh) ρ P := by
  unfold evalIdealRootCacheKC
  refine legWP_letas (irc.eval ρ, (sid.eval ρ, dh.eval ρ)) rfl <|
    legWP_letas (irc.eval ρ) rfl <| legWP_letU fun _ => legWP_letU fun _ =>
    legWP_caseOptV
      (fun _ => legWP_sample fun r hr => legWP_sample fun ck hck => hOut _ ⟨⟨hr.le, hck.le⟩, fun e he => by
        simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get] at he
        rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hr.le, hck.le⟩; exact hIrc e hm]⟩)
      (fun hit hhit => hOut _ ⟨hIrc hit (List.mem_of_mem_take (List.mem_of_find?_eq_some hhit)), hIrc⟩)

private theorem legWP_finishRecvG3_7TailKC {S : Setup} {Γ : List (Ty pqSig)}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318))
    (pqMsg aeadCt : Expr pqxdhOps Γ (B _root_.SignalPqxdh.authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy)
    (mkc : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5MkSaltCacheTy)
    (ρ : Env Γ) (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hKem : msg0.hdr.kemCt.length = kyberCtLen)
    (hCtEq : aeadCt.eval ρ = msg0.aeadCt)
    (hDk : DrKeyBytes32 (drKey.eval ρ)) (hRk : (rk1.eval ρ).length ≤ 32) (hCk : (ck1_1.eval ρ).length ≤ 32)
    (hRo : ∀ e ∈ roC.eval ρ, DrKeyBytes32 e.2)
    (hRt : ∀ e ∈ rootC.eval ρ, Pair32Bytes32 e.2)
    (hIrc : ∀ e ∈ irc.eval ρ, Pair32Bytes32 e.2) :
    LegWPH (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc) ρ
      (M5SchedResOK q) := by
  unfold finishRecvG3_7TailKC
  set dk0 := drKey.eval ρ; set rk0 := rk1.eval ρ; set ms0 := mkSeed.eval ρ; set c10 := ck1_1.eval ρ
  set ad0 := ad.eval ρ; set pq0 := pqMsg.eval ρ; set ct0 := aeadCt.eval ρ
  set rc0 := roC.eval ρ; set rrc0 := rootC.eval ρ; set irc0 := irc.eval ρ; set mkc0 := mkc.eval ρ
  refine legWP_letas (dk0, (rk0, (ms0, (c10, (ad0, (pq0, (ct0, (rc0, (rrc0, (irc0, mkc0)))))))))) rfl <|
    legWP_letas dk0 rfl <| legWP_letas rk0 rfl <|
    legWP_letas ms0 rfl <| legWP_letas c10 rfl <|
    legWP_letas ad0 rfl <| legWP_letas pq0 rfl <|
    legWP_letas ct0 rfl <| legWP_letas rc0 rfl <|
    legWP_letas rrc0 rfl <| legWP_letas irc0 rfl <|
    legWP_letas mkc0 rfl <|
    legWP_query (.spqrInitRecv 32 _) fun _ _ =>
    legWP_caseOptV (fun _ => ⟨(fun _ _ _ _ h => by cases h), hRo, hRt, hIrc⟩) fun _ _ =>
    legWP_query (.deriveMsgKeys 32) fun _ _ =>
    legWP_query (.aeadDec 8318 _ _) fun pt? hdec =>
    legWP_caseOptV (fun _ => ⟨(fun _ _ _ _ h => by cases h), hRo, hRt, hIrc⟩) fun pt hpt0 => ?_
  have hpt : pt.length ≤ msg0.aeadCt.length := by
    have h0 := honest_aeadDec hdec hpt0
    simpa only [Expr.eval, eval_v_step, eval_v_refl, Env.get, hCtEq] using h0
  refine ⟨fun dk' rk' ck' pt' h => ?_, hRo, hRt, hIrc⟩
  cases h
  exact respFit_aRecvUnfresh q msg0 hq hKem hDk hRk hCk hpt

set_option linter.unusedSimpArgs false in
theorem legWP_evalRecvScheduleG3_7KC {S : Setup} {K_on K_ro : ℕ}
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env Δ) (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hp : PreparedM5RecvOK msg0 ((v p).eval ρ))
    (hIrc : ∀ e ∈ ((v mst).eval ρ).2.1, Pair32Bytes32 e.2) :
    LegWPH (evalRecvScheduleG3_7KC K_on K_ro mst p) ρ (M5SchedResOK q) := by
  unfold evalRecvScheduleG3_7KC
  have hBase := hp.2.2.1
  have hCtEq : (((v p).eval ρ).2.2.2.2.2.2.1).2.2.2 = msg0.aeadCt := by
    rw [hp.2.1]; rfl
  refine legWP_letas ((v p).eval ρ).2.2.2.2.2.2.2.2.2.2.1.1 (by simp [Expr.eval, Env.get]) <|
    legWP_caseOptV (fun _ => ?_) (fun s hs => ?_)
  · refine legWP_hkdfRoC_bytes (by simpa [Env.get] using hBase.ro_ok) fun rDr ⟨hdk, hroC'⟩ =>
      legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rRk ⟨hrk1, hrtC'⟩ =>
      legWP_query .chainKdfSeed fun _ _ => legWP_query .chainKdfNext fun _ hc1 =>
        legWP_finishRecvG3_7TailKC _ _ _ _ _ _ _ _ _ _ _ _ q msg0 hq hp.1
          (by simpa only [pkmAeadCt,
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmrMsg,
            eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtEq)
          hdk hrk1 (honest_chainKdfNext hc1).le hroC' hrtC'
          (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc)
  · have hsOK := hp.2.2.2.1 s (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hs)
    refine legWP_ite (fun _ => ?_) (fun _ => ?_)
    · exact legWP_finishRecvG3_7TailKC _ _ _ _ _ _ _ _ _ _ _ _ q msg0 hq hp.1
        (by simpa only [pkmAeadCt,
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmrMsg,
          eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtEq)
        hsOK.1 hsOK.2.1 hsOK.2.2.1
        (by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.ro_ok)
        (by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.root_ok)
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc)
    · refine legWP_evalIdealRootCacheKC _ _ _ _
        (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc)
        fun rIrc ⟨hPair, hIrc'⟩ =>
        legWP_query .chainKdfSeed fun _ _ => legWP_query .chainKdfNext fun _ hc1 =>
          legWP_finishRecvG3_7TailKC _ _ _ _ _ _ _ _ _ _ _ _ q msg0 hq hp.1
            (by simpa only [pkmAeadCt,
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmrMsg,
              eval_v_step, eval_v_refl, Expr.eval, Env.get] using hCtEq)
            hsOK.1 hPair.1 (honest_chainKdfNext hc1).le
            (by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.ro_ok)
            (by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.root_ok)
            hIrc'

set_option linter.unusedSimpArgs false in
theorem legWP_finishAuthM5RecvKC (checkAuth : Bool) {S : Setup} {K_on : ℕ}
    {Γ₁ Δ : List (Ty pqSig)} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hTag : match (v tag).eval ρ with
      | .inl opkT => CkBaseInv opkT.2.2.2.2.2.2.1
      | .inr noOpkT => CkBaseInv noOpkT.2.2.2.2.2.1)
    (hSr : M5SchedResOK q (schedRes.eval ρ))
    {P : RSM5.denote → Prop} (hOut : ∀ rsm, RespFit q rsm.1 ∧ M5StateInv rsm.2 → P rsm) :
    LegWPH (finishAuthM5RecvKC checkAuth S K_on tag schedRes) ρ P := by
  unfold finishAuthM5RecvKC
  rcases hsrEq : schedRes.eval ρ with ⟨res?, roC, rootC, irc, mkc⟩
  rw [hsrEq] at hSr
  obtain ⟨hResU, hRo, hRt, hIrc⟩ := hSr
  refine legWP_letas (res?, (roC, (rootC, (irc, mkc)))) hsrEq <|
    legWP_letas res? rfl <| legWP_letas roC (by simp [Expr.eval, Env.get]) <|
    legWP_letas rootC (by simp [Expr.eval, Env.get]) <| legWP_letas irc (by simp [Expr.eval, Env.get]) <|
    legWP_letas mkc (by simp [Expr.eval, Env.get]) <|
    legWP_caseSumV (fun opkT htg => ?_) (fun noOpkT htg => ?_)
  · simp only [eval_v_step] at htg; rw [htg] at hTag
    rcases opkT with ⟨kjo, kE, bE, oE, usedT, msg, hstDec⟩
    (iterate 6 (apply legWP_letU; intro _))
    refine legWP_letas hstDec rfl <| legWP_letas hstDec.1 rfl <| legWP_caseOptV
      (fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
        (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
          (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hRo)
          (by simpa [Env.get] using hRt)), hIrc⟩)
      (fun rv hrv => ?_)
    simp only [eval_v_step, eval_v_refl, Env.get] at hrv
    rcases rv with ⟨drKey, rk1, ck11, pt⟩
    have hResp := hResU drKey rk1 ck11 pt hrv
    refine legWP_letas drKey rfl <| legWP_letas rk1 (by simp [Expr.eval, Env.get]) <|
      legWP_letas ck11 (by simp [Expr.eval, Env.get]) <| legWP_letas pt (by simp [Expr.eval, Env.get]) <|
      legWP_letE fun opks' hopks' => ?_
    have hopkOK : ∀ e ∈ opks', OpkEntryOK e.2 := by
      rw [hopks']; intro e he
      simp only [eMap, Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he; have h0 := hTag.opk_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0
    refine legWP_bindV_triv _ fun _ => legWP_caseOptV
      (fun _ => hOut _ ⟨by simpa [aRecvUnfresh, Expr.eval, Env.get] using hResp,
        ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
          (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hRo)
          (by simpa [Env.get] using hRt)), hIrc⟩)
      (fun _ _ => legWP_ite
        (fun _ => legWP_letU fun _ => legWP_bindV_triv _ fun _ => legWP_letU fun _ => hOut _ ⟨trivial,
          ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hRo)
            (by simpa [Env.get] using hRt)), hIrc⟩)
        (fun _ => hOut _ ⟨trivial,
          ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hRo)
            (by simpa [Env.get] using hRt)), hIrc⟩))
  · simp only [eval_v_step] at htg; rw [htg] at hTag
    rcases noOpkT with ⟨kjl, kE, bE, usedT, msg, hstDec⟩
    (iterate 5 (apply legWP_letU; intro _))
    refine legWP_letas hstDec rfl <| legWP_letas hstDec.1 rfl <| legWP_caseOptV
      (fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
        (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
          (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hRo)
          (by simpa [Env.get] using hRt)), hIrc⟩)
      (fun rv hrv => ?_)
    simp only [eval_v_step, eval_v_refl, Env.get] at hrv
    rcases rv with ⟨drKey, rk1, ck11, pt⟩
    have hResp := hResU drKey rk1 ck11 pt hrv
    refine legWP_letas drKey rfl <| legWP_letas rk1 (by simp [Expr.eval, Env.get]) <|
      legWP_letas ck11 (by simp [Expr.eval, Env.get]) <| legWP_letas pt (by simp [Expr.eval, Env.get]) <|
      legWP_bindV_triv _ fun _ => legWP_caseOptV
        (fun _ => hOut _ ⟨by simpa [aRecvUnfresh, Expr.eval, Env.get] using hResp,
          ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hRo)
            (by simpa [Env.get] using hRt)), hIrc⟩)
        (fun _ _ => legWP_ite
          (fun _ => legWP_letU fun _ => legWP_bindV_triv _ fun _ => legWP_letU fun _ => hOut _ ⟨trivial,
            ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
              (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hRo)
              (by simpa [Env.get] using hRt)), hIrc⟩)
          (fun _ => hOut _ ⟨trivial,
            ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
              (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hRo)
              (by simpa [Env.get] using hRt)), hIrc⟩))

private theorem legWP_ret_some_sched {S : Setup} {Γ : List (Ty pqSig)}
    (sr : Expr pqxdhOps Γ m5RecvSchedResTy)
    (metaOut : Expr pqxdhOps Γ (.prod m5SlotMetaTy (.opt drKeyTy)))
    (ρ : Env Γ) (q : AuthQuery S) (h : M5SchedResOK q (sr.eval ρ)) :
    LegWPH (.ret (.some (.pair sr metaOut))) ρ
      (fun pre? => ∀ pre, pre? = some pre → M5SchedResOK q pre.1) :=
  fun _ hEq => by cases hEq; exact h

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem legWP_evalSlotRecvSchedPreKC {S : Setup} {K_on K_ro : ℕ}
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hp : PreparedM5RecvOK msg0 ((v p).eval ρ))
    (hIrc : ∀ e ∈ ((v mst).eval ρ).2.1, Pair32Bytes32 e.2) :
    LegWPH (evalSlotRecvSchedPreKC K_on K_ro mst metaV p) ρ
      (fun pre? => ∀ pre, pre? = some pre → M5SchedResOK q pre.1) := by
  unfold evalSlotRecvSchedPreKC
  have hBase := hp.2.2.1
  have hCtEq : (((v p).eval ρ).2.2.2.2.2.2.1).2.2.2 = msg0.aeadCt := by rw [hp.2.1]; rfl
  refine legWP_letas ((v p).eval ρ).2.2.2.2.2.2.2.2.2.2.1.1 (by simp [Expr.eval, Env.get]) <|
    legWP_caseOptV (fun _ => ?_) (fun s hs => ?_)
  · refine legWP_hkdfRoC_bytes (by simpa [Env.get] using hBase.ro_ok) fun rDr ⟨hdk, hroC'⟩ =>
      legWP_letas rDr.1 rfl <| legWP_letas rDr.2 (by simp [Expr.eval, Env.get]) <|
      legWP_ite (fun _ => ?_) (fun _ => ?_)
    · refine legWP_ite
        (fun _ => legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rRk ⟨_, hrtC'⟩ =>
          fun _ h => by cases h; exact ⟨(fun _ _ _ _ hc => by cases hc), hroC', hrtC', hIrc⟩)
        (fun _ => legWP_letU fun _ => legWP_ite
          (fun _ => legWP_ite
            (fun _ => fun _ h => by cases h; exact ⟨(fun _ _ _ _ hc => by cases hc), hroC', hBase.root_ok, hIrc⟩)
            (fun _ => legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rRk ⟨_, hrtC'⟩ =>
              fun _ h => by cases h; exact ⟨(fun _ _ _ _ hc => by cases hc), hroC', hrtC', hIrc⟩))
          (fun _ => legWP_letU fun _ => legWP_letU fun _ => legWP_ite
            (fun _ => legWP_sample fun r hr => legWP_letE fun rootC' hrc => fun _ h => by
              cases h; refine ⟨(fun _ _ _ _ hc => by cases hc), hroC', ?_, hIrc⟩
              intro e he; rw [hrc] at he
              simp only [Expr.eval, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get] at he
              rcases List.mem_cons.mp he with rfl | hm <;>
                [exact ⟨hr.le, by simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB, Expr.eval,
                  pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.ReductionDsl.Ops.sum]⟩;
                 exact hBase.root_ok e hm])
            (fun _ => legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rRk ⟨_, hrtC'⟩ =>
              fun _ h => by cases h; exact ⟨(fun _ _ _ _ hc => by cases hc), hroC', hrtC', hIrc⟩)))
    · refine legWP_ite (fun _ => fun _ h => by cases h) fun _ =>
        legWP_rootRoC_bytes (by simpa [Env.get] using hBase.root_ok) fun rRk ⟨hrk1, hrtC'⟩ =>
        legWP_letas rRk.1.1 rfl <| legWP_letas rRk.1.2 (by simp [Expr.eval, Env.get]) <|
        legWP_letas rRk.2 (by simp [Expr.eval, Env.get]) <| legWP_letU fun _ =>
        legWP_query .chainKdfSeed fun _ _ => legWP_query .chainKdfNext fun _ hc1 =>
        legWP_query (.spqrInitRecv 32 _) fun _ _ =>
        legWP_caseOptV
          (fun _ => fun _ h => by cases h; exact ⟨(fun _ _ _ _ hc => by cases hc), hroC', hrtC', hIrc⟩)
          fun _ _ =>
        legWP_query (.deriveMsgKeys 32) fun _ _ =>
        legWP_query (.aeadDec 8318 _ _) fun pt? hdec =>
        legWP_caseOptV
          (fun _ => fun _ h => by cases h; exact ⟨(fun _ _ _ _ hc => by cases hc), hroC', hrtC', hIrc⟩)
          fun pt hpt0 => fun _ h => by
            cases h
            have hpt : pt.length ≤ msg0.aeadCt.length := by
              have h0 := honest_aeadDec hdec hpt0
              simpa only [pkmAeadCt,
                Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmrMsg,
                Expr.eval, eval_v_step, eval_v_refl, Env.get, hCtEq] using h0
            refine ⟨fun dk' rk' ck' pt' hc => ?_, hroC', hrtC', hIrc⟩
            cases hc
            exact respFit_aRecvUnfresh q msg0 hq hp.1 hdk hrk1 (honest_chainKdfNext hc1).le hpt
  · have hsOK := hp.2.2.2.1 s (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hs)
    refine legWP_letas (iasDrKeyV s) (by simp [Expr.eval, Env.get]) <|
      legWP_ite (fun _ => ?_) (fun _ => ?_)
    · refine legWP_query (.spqrInitRecv 32 _) fun _ _ =>
        legWP_caseOptV
          (fun _ => legWP_ret_some_sched _ _ _ _ ⟨(fun _ _ _ _ hc => by cases hc), hBase.ro_ok, hBase.root_ok, hIrc⟩)
          fun _ _ =>
        legWP_ite (fun hMatch => legWP_ret_some_sched _ _ _ _ (by
          have hCtBeq : msg0.aeadCt = iasAeadCtV s := by
            have h3 := (Bool.and_eq_true _ _).mp hMatch
            have h4 : (msg0.aeadCt == iasAeadCtV s) = true := by
              have h3r := h3.2
              rw [eval_bytesBeq_loc] at h3r
              simpa only [Expr.eval, eval_v_step, eval_v_refl, Env.get, pkmAeadCt, iasAeadCt, iasAeadCtV,
                Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmrMsg,
                hCtEq] using h3r
            exact beq_iff_eq.mp h4
          refine ⟨fun dk' rk' ck' pt' hc => ?_, hBase.ro_ok, hBase.root_ok, hIrc⟩
          cases hc
          exact respFit_aRecvUnfresh q msg0 hq hp.1 hsOK.1 hsOK.2.1 hsOK.2.2.1 (hCtBeq ▸ hsOK.2.2.2)))
        (fun _ => legWP_ret_some_sched _ _ _ _ ⟨(fun _ _ _ _ hc => by cases hc), hBase.ro_ok, hBase.root_ok, hIrc⟩)
    · refine legWP_letU fun _ => legWP_ite
        (fun _ => legWP_ite
          (fun _ => legWP_ret_some_sched _ _ _ _
            ⟨(fun _ _ _ _ hc => by cases hc),
              (by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.ro_ok),
              (by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.root_ok),
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc)⟩)
          (fun _ => legWP_bindV _ _ _
            (legWP_evalIdealRootCacheKC _ _ _ _
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc)
              fun rIrc hr => hr)
            fun rIrc ⟨_, hIrc'⟩ => legWP_ret_some_sched _ _ _ _
              ⟨(fun _ _ _ _ hc => by cases hc),
                (by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.ro_ok),
                (by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.root_ok),
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc')⟩))
        (fun _ => legWP_letU fun _ => legWP_letU fun _ => legWP_ite
          (fun _ => legWP_sample fun r hr => legWP_letE fun irc' hirc' =>
            legWP_ret_some_sched _ _ _ _ ⟨(fun _ _ _ _ hc => by cases hc),
              (by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.ro_ok),
              (by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.root_ok),
              by
                intro e he; simp only [eval_v_step, eval_v_refl, Expr.eval, Env.get] at he; rw [hirc'] at he
                simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get] at he
                rcases List.mem_cons.mp he with rfl | hm <;>
                  [exact ⟨hr.le, by simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB, Expr.eval,
                    pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.ReductionDsl.Ops.sum]⟩;
                   exact hIrc e hm]⟩)
          (fun _ => legWP_bindV _ _ _
            (legWP_evalIdealRootCacheKC _ _ _ _
              (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc)
              fun rIrc hr => hr)
            fun rIrc ⟨_, hIrc'⟩ => legWP_ret_some_sched _ _ _ _
              ⟨(fun _ _ _ _ hc => by cases hc),
                (by simpa only [eval_asRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.ro_ok),
                (by simpa only [eval_asRootRoCache, eval_v_step, eval_v_refl, Expr.eval, Env.get] using hBase.root_ok),
                (by simpa only [eval_v_step, eval_v_refl, Expr.eval, Env.get] using hIrc')⟩))


end SharedLegWPH

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfHonestBase
