/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds, SessOK.liftPureOp, and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK, SubstSrcOK, and fsMultiSampMacro_subst_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import kitSessTriple_substQueryRed and kitSessTriple_compileFsMultiAtomic appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKAsym`

**Not trusted.** §1 Opaque-Budget Wrapper, Zero-Op Checkers, `hybSessShp`, Asymmetric Macro/Slot Certs, & Pure `HybridCosted` Certs.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV128 BV256 Comp Env Expr FSAEADTag Iface Ops
  OTCCATag PlainT Sig Ty UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig coinOnlyBaseIface derivedMsgKeysT fig8HdrT fig8PubAdT
  fsRecvStT fsRrT fsSendStT fsaeadHeaderIface lctT liftRen lpubT slotAdT slotOtccaTargetIface
  U64 unifSamplers wireSaltCtT wireSignalHdrT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on
  foldrX_le_mul loopX_le_mul)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy hybOpMacro multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr exprWkTop1 lHeaderExpr lPubOfExpr opPtEncPk opPure opSym pkLitExpr
  saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  compileFsMultiDFAtomic emptySaltSlotAtomExpr ensureSessInit envFst2 envId1 envSwapFst2 exprWk1
  fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initHybSessStExpr
  initRealSessComp initRouterStExpr initSlotSessComp liftBaseSamp liftEnv1 liftEnvFst
  liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep mapRrWithPubExpr
  realChStep realCrStep realCsStep realDlStep realEntryTy realIjStep realTrStep renEmpty renId1
  renId2 renSwap2 renUnit2 routerQueryMacro routerStTy runLazyPubSess saltSlotStAtomTy slotChStep
  slotCrStep slotCsStep slotDlStep slotEntryTy slotIjStep slotOtccaImpl slotSessStTy slotTrStep
  evalEnvMap evalEnvMap_liftEnv1 evalEnvMap_liftEnv2 evalEnvMap_liftEnvFst liftEnv2
  substExpr substExpr_eval substQueryComp substQueryRed toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX
  SessOK.liftRe_bind SessOK.liftRe_caseOpt SessOK.liftRe_query SessOK.liftRe_ret
  SessOK.liftRe_sample_bool)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (LiftOpHooks aExprL aWorkL liftReE_sound
  mkFig8CapHooks)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_caseSum_any SessOK.liftRe_ite_any SessOK.liftRe_iter_any
  SessOK.liftRe_renameM SessOK.liftRe_sample_bv128 SessOK.liftRe_sample_bv256 SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
 RouterHooks RouterStInv SaltSlotInv SlotSessInv aeadKDecExpr_sessOK aeadKEncExpr_sessOK
 bits_maxWNat chainGenExpr_sessOK ensureSessInit_sessOK
 eqPlainExpr_sessOK eqSaltExpr_sessOK
 fig8PubAdShp hybRecShp initRealSessComp_sessOK
 initSlotSessComp_sessOK lPubOfExpr_sessOK le_maxWNat_of_fits lpubShp
 maxWNat ofCaps ofCaps_le pow2_ge_mul_sq saltOfSlotAdExpr_sessOK
 sampleMsgKeyComp_sessOK sampleU64Comp_sessOK sat_bv128 sat_bv256 sat_pk sat_plain sat_u32
 sat_u64 sat_u8 signalEncodeSerOnlyExpr_sessOK slotAdShp wireSaltCtShp wireSignalHdrShp
 lHeaderExpr_sessOK SessOK.liftReE_letE SessOK.liftReE_renameM SessOK.liftReE_wkTop1
 SessOK.liftRe_renId1 SessOK.liftRe_renId2)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SessOK.liftRe_callBinary SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftBaseSamp_ok SessOK.liftReE_pair
 SubstOK.caseOptE SubstOK.caseSumE SubstOK.iteE SubstOK.iterE SubstOK.queryE SubstOK.retE
 SubstOK.sampleE)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds SessOK.liftPureOp
 SessOK.liftReE_and SessOK.liftReE_caseOpt SessOK.liftReE_iteU SessOK.liftReE_not
 SessOK.liftReE_some liftFsExpr_renameM saltSlotShp sat_saltSlotShp_of_inv
 sessOK_of_false valFitsW_bv128 valFitsW_bv256 valFitsW_pk valFitsW_plain valFitsW_pt valFitsW_u32)

/-! ## 1. Opaque-Budget Wrapper, Zero-Op Checkers, `hybSessShp`, & Pure `HybridCosted` Certs -/

/-- Decidable syntactic check that an expression contains zero `Expr.op` nodes. -/
@[expose] def noOpsB {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpsB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpsB a && noOpsB b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpsB a && noOpsB b && noOpsB c

private theorem exprOps_of_noOpsB {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpsB e = true → ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_of_noOpsB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
    rw [noOpsB, Bool.and_eq_true] at h; exact ⟨exprOps_of_noOpsB a h.1, exprOps_of_noOpsB b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨exprOps_of_noOpsB a h.1.1, exprOps_of_noOpsB b h.1.2, exprOps_of_noOpsB c h.2⟩

theorem exprWork_zero_of_noOpsB {S : Sig} {O : Ops S}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : noOpsB e = true) (ρ : Env Γ) :
    exprWork opX e ρ ≤ 0 := by
  simpa only [Nat.zero_mul] using
    exprWork_le_cost_on (P := fun _ => False) (cOp := 0) (fun _ h => h.elim) e (exprOps_of_noOpsB e he) ρ

@[expose] def optMax2 : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (max a b)
  | _, _ => none

/-- Returns `some m` when `e` contains no `.op`, `.add`, `.mulK`, `.cons`, or `.foldrB` nodes and
all static nat/fuel constants in `e` are bounded by `m`. -/
@[expose] def pureBoundE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Option ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => some 0
  | _, _, .nat n => some n
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b => optMax2 (pureBoundE a) (pureBoundE b)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => pureBoundE a
  | _, _, .divK k a | _, _, .modK k a => optMax2 (some k) (pureBoundE a)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      optMax2 (some K) (optMax2 (pureBoundE a) (pureBoundE b))
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      optMax2 (pureBoundE c) (optMax2 (pureBoundE a) (pureBoundE b))
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .foldrB _ _ _ _ | _, _, .op _ _ => none

private theorem optMax2_eq_some {o1 o2 : Option ℕ} {m : ℕ} (h : optMax2 o1 o2 = some m) :
    ∃ a b, o1 = some a ∧ o2 = some b ∧ m = max a b := by
  cases o1 with | none => cases h | some a => cases o2 with | none => cases h | some b => cases h; exact ⟨a, b, rfl, rfl, rfl⟩

theorem noOpsB_of_pureBoundE {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {m : ℕ}, pureBoundE e = some m → noOpsB e = true
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .not a, _, h | _, _, .fst a, _, h | _, _, .snd a, _, h | _, _, .inl a, _, h
  | _, _, .inr a, _, h | _, _, .some a, _, h | _, _, .len a, _, h | _, _, .tconst a, _, h => noOpsB_of_pureBoundE a h
  | _, _, .divK _ a, _, h | _, _, .modK _ a, _, h => let ⟨_, _, _, hb, _⟩ := optMax2_eq_some h; noOpsB_of_pureBoundE a hb
  | _, _, .sub a b, _, h | _, _, .lt a b, _, h | _, _, .eqN a b, _, h | _, _, .and a b, _, h
  | _, _, .pair a b, _, h | _, _, .take a b, _, h | _, _, .tget a b, _, h | _, _, .letE a b, _, h => by
    obtain ⟨_, _, ha, hb, _⟩ := optMax2_eq_some h
    simp only [noOpsB, noOpsB_of_pureBoundE a ha, noOpsB_of_pureBoundE b hb, Bool.and_self]
  | _, _, .appendL _ a b, _, h | _, _, .findB _ a b, _, h | _, _, .anyB _ a b, _, h
  | _, _, .mapB _ a b, _, h => by
    obtain ⟨_, _, _, h2, _⟩ := optMax2_eq_some h; obtain ⟨_, _, ha, hb, _⟩ := optMax2_eq_some h2
    simp only [noOpsB, noOpsB_of_pureBoundE a ha, noOpsB_of_pureBoundE b hb, Bool.and_self]
  | _, _, .ite c a b, _, h | _, _, .caseOpt c a b, _, h | _, _, .caseSum c a b, _, h
  | _, _, .tset c a b, _, h => by
    obtain ⟨_, _, hc, h2, _⟩ := optMax2_eq_some h; obtain ⟨_, _, ha, hb, _⟩ := optMax2_eq_some h2
    simp only [noOpsB, noOpsB_of_pureBoundE c hc, noOpsB_of_pureBoundE a ha, noOpsB_of_pureBoundE b hb, Bool.and_self]
  | _, _, .add _ _, _, h | _, _, .mulK _ _, _, h | _, _, .cons _ _, _, h
  | _, _, .foldrB _ _ _ _, _, h | _, _, .op _ _, _, h => by cases h

theorem exprFitsW_of_pureBoundE {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {m : ℕ},
      pureBoundE e = some m → Fits w m → ∀ ρ : Env Γ, exprFitsW w enc e ρ
  | _, _, .var _, _, _, _, _ | _, _, .unit, _, _, _, _ | _, _, .bool _, _, _, _, _
  | _, _, .none, _, _, _, _ | _, _, .nil, _, _, _, _ => trivial
  | _, _, .nat _, _, h, hm, _ => by cases h; exact hm
  | _, _, .not a, _, h, hm, ρ | _, _, .fst a, _, h, hm, ρ | _, _, .snd a, _, h, hm, ρ
  | _, _, .inl a, _, h, hm, ρ | _, _, .inr a, _, h, hm, ρ | _, _, .some a, _, h, hm, ρ
  | _, _, .len a, _, h, hm, ρ | _, _, .tconst a, _, h, hm, ρ => exprFitsW_of_pureBoundE a h hm ρ
  | _, _, .divK k a, _, h, hm, ρ | _, _, .modK k a, _, h, hm, ρ => by
    obtain ⟨_, b, hk, ha, rfl⟩ := optMax2_eq_some h; cases hk
    exact ⟨lt_of_le_of_lt (Nat.le_max_left _ _) hm, exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_right _ _) hm) ρ⟩
  | _, _, .sub a b, _, h, hm, ρ | _, _, .lt a b, _, h, hm, ρ | _, _, .eqN a b, _, h, hm, ρ
  | _, _, .and a b, _, h, hm, ρ | _, _, .pair a b, _, h, hm, ρ | _, _, .take a b, _, h, hm, ρ
  | _, _, .tget a b, _, h, hm, ρ => by
    obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h
    exact ⟨exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm) ρ,
      exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm) ρ⟩
  | _, _, .letE a b, _, h, hm, ρ => by
    obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h
    exact ⟨exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm) ρ,
      exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm) _⟩
  | _, _, .appendL K a b, _, h, hm, ρ => by
    obtain ⟨_, m2, hK, h2, rfl⟩ := optMax2_eq_some h; cases hK; obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h2
    have hm2 : Fits w (max ma mb) := lt_of_le_of_lt (Nat.le_max_right _ _) hm
    exact ⟨lt_of_le_of_lt (Nat.le_max_left _ _) hm, exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm2) ρ,
      exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm2) ρ⟩
  | _, _, .findB K a b, _, h, hm, ρ | _, _, .anyB K a b, _, h, hm, ρ | _, _, .mapB K a b, _, h, hm, ρ => by
    obtain ⟨_, m2, hK, h2, rfl⟩ := optMax2_eq_some h; cases hK; obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h2
    have hm2 : Fits w (max ma mb) := lt_of_le_of_lt (Nat.le_max_right _ _) hm
    exact ⟨lt_of_le_of_lt (Nat.le_max_left _ _) hm, exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm2) ρ,
      fun x _ => exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm2) (.cons x ρ)⟩
  | _, _, .ite c a b, _, h, hm, ρ => by
    obtain ⟨mc, m2, hc, h2, rfl⟩ := optMax2_eq_some h; obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h2
    have hm2 : Fits w (max ma mb) := lt_of_le_of_lt (Nat.le_max_right _ _) hm
    refine ⟨exprFitsW_of_pureBoundE c hc (lt_of_le_of_lt (Nat.le_max_left _ _) hm) ρ, ?_⟩
    split_ifs
    · exact exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm2) ρ
    · exact exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm2) ρ
  | _, _, .caseOpt c a b, _, h, hm, ρ => by
    obtain ⟨mc, m2, hc, h2, rfl⟩ := optMax2_eq_some h; obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h2
    have hm2 : Fits w (max ma mb) := lt_of_le_of_lt (Nat.le_max_right _ _) hm
    refine ⟨exprFitsW_of_pureBoundE c hc (lt_of_le_of_lt (Nat.le_max_left _ _) hm) ρ, ?_⟩
    cases c.eval ρ with
    | none => exact exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm2) ρ
    | some x => exact exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm2) (.cons x ρ)
  | _, _, .caseSum c a b, _, h, hm, ρ => by
    obtain ⟨mc, m2, hc, h2, rfl⟩ := optMax2_eq_some h; obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h2
    have hm2 : Fits w (max ma mb) := lt_of_le_of_lt (Nat.le_max_right _ _) hm
    refine ⟨exprFitsW_of_pureBoundE c hc (lt_of_le_of_lt (Nat.le_max_left _ _) hm) ρ, ?_⟩
    cases c.eval ρ with
    | inl x => exact exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm2) (.cons x ρ)
    | inr y => exact exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm2) (.cons y ρ)
  | _, _, .tset c a b, _, h, hm, ρ => by
    obtain ⟨mc, m2, hc, h2, rfl⟩ := optMax2_eq_some h; obtain ⟨ma, mb, ha, hb, rfl⟩ := optMax2_eq_some h2
    have hm2 : Fits w (max ma mb) := lt_of_le_of_lt (Nat.le_max_right _ _) hm
    exact ⟨exprFitsW_of_pureBoundE c hc (lt_of_le_of_lt (Nat.le_max_left _ _) hm) ρ,
      exprFitsW_of_pureBoundE a ha (lt_of_le_of_lt (Nat.le_max_left _ _) hm2) ρ,
      exprFitsW_of_pureBoundE b hb (lt_of_le_of_lt (Nat.le_max_right _ _) hm2) ρ⟩
  | _, _, .add _ _, _, h, _, _ | _, _, .mulK _ _, _, h, _, _ | _, _, .cons _ _, _, h, _, _
  | _, _, .foldrB _ _ _ _, _, h, _, _ | _, _, .op _ _, _, h, _, _ => by cases h

@[expose, reducible] def Fig8OpW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :=
  (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ

section PureAndSlotAsym

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}

local notation "OpW" => Fig8OpW ℓ Pt C Dh encPt encT lam
local notation "RH" cap:max opW:max => RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam) cap (maxWNat w) opW

/-- Opaque `≤` wrapper shielding large symbolic `aWorkL` bounds in local hypotheses from `omega`. -/
structure ShieldLe (a b : ℕ) : Prop where
  out : a ≤ b

theorem SessOK.shieldB {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    ∃ B' : ℕ, ShieldLe B' B ∧ SessOK w enc A Wd P c Q B' :=
  ⟨B, ⟨le_rfl⟩, h⟩

theorem SessOK.opaqueB_le {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    ∃ B' : ℕ, B' ≤ B ∧ SessOK w enc A Wd P c Q B' :=
  ⟨B, le_rfl, h⟩

omit [BitCodec Pt] [SampleableType Pt] in
theorem liftQFree_of_noOpsB {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      noOpsB e = true → LiftQFree (W := W) C K Dh encPt encT decT lam e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => liftQFree_of_noOpsB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
    rw [noOpsB, Bool.and_eq_true] at h
    have ha := liftQFree_of_noOpsB (W := W) a h.1; have hb := liftQFree_of_noOpsB (W := W) b h.2
    unfold LiftQFree at ha hb ⊢
    simp only [liftReX, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
      Computational.Proofs.ReductionDsl.OpQuery.qFree] at ha hb ⊢
    simp only [ha, hb, Bool.and_self]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at h
    have ha := liftQFree_of_noOpsB (W := W) a h.1.1; have hb := liftQFree_of_noOpsB (W := W) b h.1.2
    have hc := liftQFree_of_noOpsB (W := W) c h.2
    unfold LiftQFree at ha hb hc ⊢
    simp only [liftReX, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
      Computational.Proofs.ReductionDsl.OpQuery.qFree] at ha hb hc ⊢
    simp only [ha, hb, hc, Bool.and_self]

theorem SessOK.liftRe_ret_pure {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    {m : ℕ} (hb : pureBoundE e = some m) (hm : Fits w m)
    (hQ : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Q 0 :=
  SessOK.liftRe_ret (B := 0) e (liftQFree_of_noOpsB e (noOpsB_of_pureBoundE e hb))
    (fun ρ _ _ => exprFitsW_of_pureBoundE e hb hm ρ) hQ
    (fun ρ _ _ => exprWork_zero_of_noOpsB e (noOpsB_of_pureBoundE e hb) ρ)

@[expose] def hybHsShp (capK uMax maxNat : ℕ) :
    Shp (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (CryptoGames.FSAEAD.Thm5.Costed.hsTy (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))) :=
  (((((), uMax), (uMax, uMax * (maxForwardJumps + 1))), ((), ((), ()))),
    (((uMax, hybRecShp capK maxNat), (uMax, uMax)),
      ((uMax * (maxForwardJumps + 1), (capK + 2, capK)), ((capK + 2, capK), ()))))

@[expose] def hybSessShp (capK uMax maxNat : ℕ) : Shp (hybSessStTy ℓ Pt) :=
  (hybHsShp capK uMax maxNat,
    ((), ((capK + 2, capK), (uMax * (maxForwardJumps + 1), ((capK + 2, capK), (capK + 2, capK))))))

section HybShpProof
set_option linter.unusedSectionVars false

theorem sat_hybHsShp_of_inv {capK u uMax maxNat : ℕ} (hu : u ≤ uMax) (hum : uMax ≤ maxNat)
    {s : (hybSessStTy ℓ Pt).denote} (h : HybSessInv capK u maxNat s) :
    Sat (aEnc ℓ Pt) _ (hybHsShp capK uMax maxNat) s.1 := by
  have hmul : u * (maxForwardJumps + 1) ≤ uMax * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
  rcases s with ⟨⟨⟨⟨⟨b, ls⟩, ⟨corrAt, rIdx⟩⟩, ⟨ended, win, lf⟩⟩, ⟨⟨inTr, chs⟩, ⟨⟨nK, keysT⟩, ⟨corrK, sk⟩⟩⟩⟩, sl⟩
  rcases h with ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, _⟩
  refine ⟨⟨⟨⟨trivial, h1.trans hu⟩, ⟨?_, h3.trans hmul⟩⟩, ⟨trivial, trivial, trivial⟩⟩,
    ⟨⟨⟨h6.trans hu, fun r hr => let ⟨r1, r2, r3, r4, r5⟩ := h8 r hr; ⟨r1.trans (hu.trans hum), r3, r4, r2.trans (hu.trans hum), r5⟩⟩,
      ⟨h7.trans hu, fun c hc => (h9 c hc).trans hu⟩⟩,
      ⟨⟨h4.trans hmul, fun i => ?_⟩, ⟨?_, fun _ => trivial⟩⟩⟩⟩
  · cases corrAt with | none => exact trivial | some c => exact (h2 c rfl).trans hu
  · change Sat (aEnc ℓ Pt) (.opt BV256) (capK + 2, capK) (keysT i)
    cases hki : keysT i with | none => exact trivial | some mk => exact h10 i mk hki
  · cases corrK with | none => exact trivial | some ck => exact h11 ck rfl

theorem sat_hybSessShp_of_inv {capK u uMax maxNat : ℕ} (hu : u ≤ uMax) (hum : uMax ≤ maxNat)
    {s : (hybSessStTy ℓ Pt).denote} (h : HybSessInv capK u maxNat s) :
    Sat (aEnc ℓ Pt) (hybSessStTy ℓ Pt) (hybSessShp capK uMax maxNat) s := by
  have hmul : u * (maxForwardJumps + 1) ≤ uMax * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
  refine ⟨sat_hybHsShp_of_inv hu hum h, ?_⟩
  rcases s with ⟨hs, _ | w0 | ⟨pos, w', mk⟩⟩
  · exact trivial
  · exact h.2.2.2.2.2.2.2.2.2.2.2
  · have hsl := h.2.2.2.2.2.2.2.2.2.2.2; exact ⟨hsl.1.trans hmul, hsl.2.1, hsl.2.2⟩

end HybShpProof

/-! ### Asymmetric `(capK, capQ)` Macro Certificates (`capK ≤ capQ`) -/

section AsymMacros

variable {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I hw0 e
local notation "SO" => SessOK w (aEnc ℓ Pt) A Wd

omit [BitCodec Pt] [SampleableType Pt] in
private theorem asym_fixedEq {capQ u qR j capN : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW) :
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ), LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW) (.inl (.inl .u8Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ), LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW) (.inl (.inl .u32Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ), LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW) (.inl (.inl .u64Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ), LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW) (.inl (.inl .bv256Eq)) s) ∧
    (∀ s : (ℕ × ℕ) × (ℕ × ℕ), LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW) (.inl (.inl .pkEq)) s) :=
  ⟨fun _ => ⟨trivial, hBQ.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hBQ.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hBQ.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hBQ.fits_opIo (by change (1 + 1 + 1 + 1) + 1 ≤ _; omega)⟩,
   fun _ => ⟨trivial, hBQ.fits_opIo (by change (2 + 2 + 1 + 1) + 1 ≤ _; omega)⟩⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem asym_bytesEq32 {capQ u qR j capN : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (a b : ℕ × ℕ) (ha : a.1 ≤ capQ + 80) (hb : b.1 ≤ capQ + 80) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      (.inl (.inl (.bytesEq 32 32))) (a, b) :=
  ⟨trivial, hBQ.fits_opIo (by change (((32 * max a.1 b.1 + 31) / 32 + 1) + ((32 * max a.1 b.1 + 31) / 32 + 1) + 1 + 1) + 1 ≤ _; omega)⟩

private theorem eqSlotAdExpr_asym_sessOK {capK capQ u qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SO (fun ρ : Env [.prod slotAdT slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2)
      (LRe (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) (fun _ _ => True)
      (aWorkL w (RH capQ opW) (.cons (slotAdShp capK (maxWNat w), slotAdShp capQ (maxWNat w)) .nil)
        (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) := by
  refine (liftReE_sound (RH capQ opW) hHQ
    (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    (.cons (slotAdShp capK (maxWNat w), slotAdShp capQ (maxWNat w)) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨a, b⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩) (fun _ _ _ _ => trivial) le_rfl
  have hfe := asym_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩,
    ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hfe.2.2.2.2 _⟩⟩⟩,
     ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
      ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
       ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩,
        ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
          asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem eqWireSaltCtExpr_asym_sessOK {capK capQ u qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SO (fun ρ : Env [.prod wireSaltCtT wireSaltCtT] =>
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2)
      (LRe (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) (fun _ _ => True)
      (aWorkL w (RH capQ opW) (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) .nil)
        (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) := by
  refine (liftReE_sound (RH capQ opW) hHQ
    (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) .nil) ?_).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨a, b⟩, _ | _⟩; exact ⟨⟨h.1, h.2⟩, trivial⟩) (fun _ _ _ _ => trivial) le_rfl
  have hfe := asym_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩,
    asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
    ⟨⟨⟨trivial, trivial⟩, hfe.2.2.1 _⟩, ⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩⟩⟩⟩

theorem aeadKDecExpr_asym_sessOK {capK capQ u qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBK : FsMultiRouterBudget w capK u ℓ qR j) (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    SO (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aWorkL w (RH capQ opW) (.cons (ofCaps capQ 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
        (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf))) := by
  have hKlo := hBK.2.1
  have hmkLe := ofCaps_le (ℓ := ℓ) (Pt := Pt) (N₁ := 0) (N₂ := 0) (L₁ := 0) (L₂ := 0) hKQ le_rfl le_rfl derivedMsgKeysT
  exact (aeadKDecExpr_sessOK (idOf := idOf) hBQ opW hHQ).conseq
    (fun ρ h => ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ hmkLe h.1, h.2.1, h.2.2⟩)
    (fun _ y _ _ => by cases y with | none => exact trivial | some p => exact sat_plain (by omega) p) le_rfl

abbrev AeadKDecSessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (capK capQ Bkd : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
      Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
      Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
    (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
    (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) Bkd

@[expose] def aeadKDecAsymBudget (capQ : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RH capQ opW)
    (.cons (ofCaps capQ 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
    (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf))

private theorem sessOK_by_env_local {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀ : Env Γ, P ρ₀ → SO (fun ρ => P ρ ∧ ρ = ρ₀) cm Q B) : SO P cm Q B :=
  ⟨fun ρ hP hρ => (h ρ hP).fits ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).post ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).dyn ρ ⟨hP, rfl⟩ hρ⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_cap_fits_small {capQ u qR j c : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (hc : c ≤ 768 * (capQ + ℓ)) : Fits w c := by
  obtain ⟨_, _, hOpB, _, _⟩ := hBQ; change c < 2 ^ w; omega

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_bytesLit {capQ u qR j capN : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (bw : ℕ+) (bs : Bytes) (hbs : bs.length ≤ 100) (hbw : (bw : ℕ) ≤ 100) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      (.inl (.inl (.bytesLit bw bs))) () :=
  ⟨kd_cap_fits_small hBQ (by have := hBQ.2.1; change 9 * bs.length + 1 ≤ _; omega),
   hBQ.fits_opIo (by
    change (1 + ((bw.val * (0 + (bw.val + bs.length)) + 31) / 32 + 1)) + 1 ≤ _
    rw [Nat.zero_add]; have := Nat.mul_le_mul hbw (show bw.val + bs.length ≤ 200 by omega); omega)⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_pbytesLit {capQ u qR j capN : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (bw : ℕ+) (bs : List UInt8) (hbs : bs.length ≤ 64) (hbw : (bw : ℕ) ≤ 64) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      (.inl (.inl (.pbytesLit bw bs))) () :=
  ⟨kd_cap_fits_small hBQ (by have := hBQ.2.1; change 9 * bs.length + 1 ≤ _; omega),
   hBQ.fits_opIo (by
    change (1 + ((bw.val * (0 + (bw.val + bs.length)) + 31) / 32 + 1)) + 1 ≤ _
    rw [Nat.zero_add]; have := Nat.mul_le_mul hbw (show bw.val + bs.length ≤ 128 by omega); omega)⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} {capQ u qR j capN : ℕ}
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW) (ε : AEnv Γ) (pk : PublicKey) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      ε (liftFsExpr (pkLitExpr ℓ Pt C encT pk))).2 := by
  have hlen : (CryptoVerification.E2E.vecU8 pk.bytes).length = 32 := by simp [CryptoVerification.E2E.vecU8, List.Vector.toList_length]
  refine ⟨⟨trivial, kd_pbytesLit hBQ opW 32 _ (by omega) (by decide)⟩,
    ⟨kd_cap_fits_small hBQ (by change 768 * 2 ≤ _; have := hBQ.2.1; omega),
     hBQ.fits_opIo (by change (((32 * (((CryptoVerification.E2E.vecU8 pk.bytes).length + 32 - 1) / 32) + 31) / 32 + 1) + 2) + 1 ≤ _; rw [hlen]; omega)⟩⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} {capQ u qR j capN : ℕ}
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW) (ε : AEnv Γ) (ik : IdentityKey) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      ε (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr ℓ Pt C encT ik))).2 := by
  have hlen : (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length = 32 := by simp [CryptoVerification.E2E.vecU8, List.Vector.toList_length]
  refine ⟨⟨trivial, kd_pbytesLit hBQ opW 32 _ (by omega) (by decide)⟩,
    ⟨kd_cap_fits_small hBQ (by change 768 * 2 ≤ _; have := hBQ.2.1; omega),
     hBQ.fits_opIo (by change (((32 * (((CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length + 32 - 1) / 32) + 31) / 32 + 1) + 2) + 1 ≤ _; rw [hlen]; omega)⟩⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_bytesAppend8 {capQ u qR j capN : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (a b : ℕ × ℕ) (ha1 : a.1 ≤ capQ + 2) (ha2 : a.2 ≤ capQ) (hb1 : b.1 ≤ 4) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      (.inl (.inl .bytesAppend8)) (a, b) :=
  ⟨kd_cap_fits_small hBQ (by have := hBQ.2.1; change a.2 + 72 ≤ _; omega),
   hBQ.fits_opIo (by change (((32 * max a.1 b.1 + 31) / 32 + 1) + ((8 * max a.1 b.1 + 31) / 32 + 1) + 1 + ((32 * (max a.1 b.1 + 2) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem kd_signalMsgParse {capQ u qR j capN : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (opW : OpW)
    (s : ℕ × ℕ) (hs1 : s.1 ≤ capQ + 8) (hs2 : s.2 ≤ capQ + 100) :
    LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ capN opW)
      (.inl (.inl .signalMsgParse)) s := by
  have hQlo := hBQ.2.1
  have hc8 : Fits w 8 := kd_cap_fits_small hBQ (by omega)
  have hc32 : Fits w 32 := kd_cap_fits_small hBQ (by omega)
  have hc256 : Fits w 256 := kd_cap_fits_small hBQ (by omega)
  have hcs : Fits w s.2 := lt_of_le_of_lt hs2 (kd_cap_fits_small hBQ (by omega))
  refine ⟨⟨⟨hc8, hc256, hc32, hc32⟩, hcs, hcs, hcs⟩, hBQ.fits_opIo ?_⟩
  change (((32 * s.1 + 31) / 32 + 1) + ((1 + (2 + (1 + 1 + 1) + 1) + 1 +
    (((32 * (s.1 + (ℓ / 32 + 18)) + 31) / 32 + 1) + (((32 * (s.1 + (ℓ / 32 + 18)) + 31) / 32 + 1) +
      (((32 * (s.1 + (ℓ / 32 + 18)) + 31) / 32 + 1 + 1) + 1) + 1) + 1)) + 1)) + 1 ≤ _
  omega

@[expose] def aeadKDecParseScrutExpr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) :
    Expr (atomicFsOps ℓ Pt C encT) [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] (.opt ReductionDsl.signalParsedT) :=
  let vArg : Expr (atomicFsOps ℓ Pt C encT) [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) := .var .zero
  opPure ℓ Pt C encT .signalMsgParse
    (opPure ℓ Pt C encT .bytesAppend8
      (.pair (Expr.fst (Expr.fst (Expr.snd (Expr.snd vArg)))) (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit)))

@[expose] def aeadKDecSomeBodyExpr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT) [ReductionDsl.signalParsedT, .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] (.opt PlainT) :=
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [ReductionDsl.signalParsedT, argT]
  let vP : Expr (atomicFsOps ℓ Pt C encT) Γ₁ ReductionDsl.signalParsedT := .var .zero
  let vArg1 : Expr (atomicFsOps ℓ Pt C encT) Γ₁ argT := .var (.succ .zero)
  let mk1 := Expr.fst vArg1; let ad1 := Expr.fst (Expr.snd vArg1); let w1 := Expr.fst (Expr.snd (Expr.snd vArg1)); let hdr1 := Expr.fst (Expr.snd ad1)
  let ids : Expr (atomicFsOps ℓ Pt C encT) Γ₁ (.prod ReductionDsl.IdKey ReductionDsl.IdKey) :=
    Expr.ite (.eqN (.modK 2 (Expr.fst hdr1)) (.nat 1))
      (.pair (Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr ℓ Pt C encT (idOf .A)) (Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr ℓ Pt C encT (idOf .B)))
      (.pair (Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr ℓ Pt C encT (idOf .B)) (Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr ℓ Pt C encT (idOf .A)))
  let fullWire := opPure ℓ Pt C encT .bytesAppend8 (.pair (Expr.fst w1) (opPure ℓ Pt C encT .u64LeBytes (Expr.snd w1)))
  let macOk := opSym ℓ Pt C encT .signalMsgVerifyMac (.pair fullWire (.pair (Expr.snd (Expr.snd (Expr.snd vP))) (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.snd mk1)))))
  let hdrOk := Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr ℓ Pt C encT (.pair (Expr.fst vP) (Expr.snd (Expr.snd vP))) (lHeaderExpr ℓ Pt C encT ad1)
  .ite (.and macOk hdrOk) (opSym ℓ Pt C encT .aes256CbcDec (.pair (Expr.fst (Expr.fst mk1)) (.pair (Expr.snd (Expr.fst mk1)) (Expr.fst (Expr.snd vP))))) .none

@[expose] def aeadKDecParseBudget (w capK capQ : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ (maxWNat w) opW)
    (.cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
    (liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT))

@[expose] def aeadKDecSomeWork (idOf : Party → IdentityKey) (w capK capQ cCt cPq cAd : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capQ (maxWNat w) opW)
    (.cons (ofCaps capQ 0 0 ReductionDsl.signalHdrT, ((cCt + 2, cCt), ((cPq + 2, cPq), (cAd + 2, cAd))))
      (.cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil))
    (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf))

private theorem aeadKDecExpr_parse_sessOK {capQ u qR j : ℕ} (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd) (capK : ℕ) :
    SO (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT)))
      (fun ρ res => ∀ p, res = some p → p.2.1.length + p.2.2.1.length +
        Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen p.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8)
      (aeadKDecParseBudget w capK capQ opW) := by
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let εArg : AEnv [argT] := .cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil
  let eParse : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [argT] (.opt ReductionDsl.signalParsedT) :=
    liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT)
  have hqParse : LiftQFree (W := W) C K Dh encPt encT decT lam eParse := by
    unfold LiftQFree; rw [Computational.Proofs.WordRAM.Session.LiftReExprSOK.qFree_liftReX_eq]; rfl
  have hParseRet := liftReE_sound (RH capQ opW) hHQ eParse εArg
    ⟨⟨⟨trivial, ⟨trivial, kd_bytesLit hBQ opW 8 (List.replicate 8 0#8) (by simp) (by decide)⟩⟩,
      kd_bytesAppend8 hBQ opW _ _ le_rfl le_rfl (by change ((List.replicate 8 0#8).length + 8 - 1) / 8 ≤ 4; simp)⟩,
     kd_signalMsgParse hBQ opW _ (by change max (capQ + 2) ((8 + 8 - 1) / 8) + 2 ≤ _; omega) (by change capQ + 72 ≤ _; omega)⟩
  unfold liftReE at hParseRet ⊢
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 eParse hqParse] at hParseRet ⊢
  refine Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.ret A Wd
    (fun ρ hp hρ => (SessOK.ret_dest hParseRet ρ (by rcases ρ with _ | ⟨⟨mk, ad, ct⟩, _ | _⟩; exact ⟨⟨hp.1, hp.2.1, hp.2.2⟩, trivial⟩) hρ).1)
    (fun ρ hp hρ p hpEq => ?_)
    (fun ρ hp hρ => (SessOK.ret_dest hParseRet ρ (by rcases ρ with _ | ⟨⟨mk, ad, ct⟩, _ | _⟩; exact ⟨⟨hp.1, hp.2.1, hp.2.2⟩, trivial⟩) hρ).2.1)
  have hev : (liftReX C K Dh encPt encT decT lam eParse).eval ρ = (aeadKDecParseScrutExpr ℓ Pt C encT).eval ρ :=
    (Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX_eval C K Dh encPt encT decT lam eParse ρ).trans
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr_eval _ ρ)
  rw [hev] at hpEq; rcases ρ with _ | ⟨⟨mk, ad, ⟨⟨ser, tag⟩, cSalt⟩⟩, _ | _⟩; rcases p with ⟨hdr, ct, pq, ad?⟩
  have hparse_eq : (ReductionDsl.atomicPureOps ℓ Pt).eval .signalMsgParse
      (ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8) = some (hdr, ct, pq, ad?) := hpEq
  have hsum := Computational.Proofs.WordRAM.Session.Fig8ProtoLen.signalMsgParse_eval_sum_le ℓ Pt _ hparse_eq
  have hlen : (ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8).length = ser.length + 8 := by rw [List.length_append, List.length_take, List.length_replicate]; rfl
  change ct.length + pq.length + Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen ad? ≤ ser.length + 8; omega

private theorem aeadKDecSomeBody_aOk {capK capQ u qR j cCt cPq cAd : ℕ} (hw0 : 0 < w)
    (hBQ : FsMultiRouterBudget w capQ u ℓ qR j) (hcPq : cPq ≤ capQ + 72) (hcAd : cAd ≤ capQ + 72) (opW : OpW) :
    (aExprL w (RH capQ opW)
      (.cons (ofCaps capQ 0 0 ReductionDsl.signalHdrT, ((cCt + 2, cCt), ((cPq + 2, cPq), (cAd + 2, cAd))))
        (.cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil))
      (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf))).2 := by
  have hQlo := hBQ.2.1; have hbm : ReductionDsl.bits (maxWNat w) ≤ w := bits_maxWNat hw0
  have h1 : Fits w 1 := kd_cap_fits_small hBQ (by omega); have h2 : Fits w 2 := kd_cap_fits_small hBQ (by omega)
  have hfe := asym_fixedEq (capN := maxWNat w) hBQ opW
  have hu64 : LiftReExprSOK.opObl w (RH capQ opW) (.inl (.inl .u64LeBytes)) (capQ + 2, capQ) :=
    ⟨kd_cap_fits_small hBQ (by change 9 * 8 + 1 ≤ _; omega), hBQ.fits_opIo (by change (1 + ((8 * (capQ + 2 + 8) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩
  have hu8 := fun v => (⟨kd_cap_fits_small hBQ (by change 768 * 1 ≤ _; omega), hBQ.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩ :
    LiftReExprSOK.opObl w (RH capQ opW) (.inl (.inl (.u8Lit v))) ())
  have hu32 : LiftReExprSOK.opObl w (RH capQ opW) (.inl (.inl .u32OfNat)) (maxWNat w) :=
    ⟨kd_cap_fits_small hBQ (by change 768 * 1 ≤ _; omega),
     Computational.Proofs.WordRAM.Session.RouterMacroCerts.fits_opIo_of_w hBQ.1 (by change (ReductionDsl.bits (maxWNat w) / 256 + 1 + 1) + 1 ≤ w + 64; omega)⟩
  exact ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, hu64⟩⟩, kd_bytesAppend8 hBQ opW _ _ le_rfl le_rfl (by change 1 ≤ 4; omega)⟩,
         ⟨trivial, ⟨⟨⟨h2, trivial⟩, h1⟩, ⟨kd_idKeyLit hBQ opW _ _, kd_idKeyLit hBQ opW _ _⟩, ⟨kd_idKeyLit hBQ opW _ _, kd_idKeyLit hBQ opW _ _⟩⟩,
          ⟨⟨⟨h2, trivial⟩, h1⟩, ⟨kd_idKeyLit hBQ opW _ _, kd_idKeyLit hBQ opW _ _⟩, ⟨kd_idKeyLit hBQ opW _ _, kd_idKeyLit hBQ opW _ _⟩⟩, trivial⟩⟩, trivial⟩,
       ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨⟨⟨trivial, hu8 _⟩, ⟨⟨trivial, kd_pkLit hBQ opW _ _, ⟨trivial, trivial⟩⟩, ⟨⟨⟨trivial, h1⟩, hu32⟩, trivial⟩⟩⟩, ⟨trivial, trivial⟩⟩⟩⟩,
        ⟨⟨⟨trivial, trivial⟩, hfe.1 _⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.2 _⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
          ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change cPq + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
           ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
             asym_bytesEq32 hBQ opW _ _ (by change cAd + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩

theorem aeadKDecExpr_joint_sessOK {capK capQ u qR j Bsome : ℕ}
    (hBK : FsMultiRouterBudget w capK u ℓ qR j) (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd)
    (hBsome : ∀ cCt cPq cAd : ℕ, cCt ≤ capQ + 72 → cPq ≤ capQ + 72 → cAd ≤ capQ + 72 →
      cCt + cPq + cAd ≤ capQ + 74 → aeadKDecSomeWork idOf w capK capQ cCt cPq cAd opW ≤ Bsome) :
    SO (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aeadKDecParseBudget w capK capQ opW + Bsome) := by
  have hKlo := hBK.2.1; have hQlo := hBQ.2.1
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let P0 : Env [argT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
    Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2
  let Qe : Env [argT] → Option (ReductionDsl.signalParsedT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun ρ res => ∀ p, res = some p → p.2.1.length + p.2.2.1.length +
      Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen p.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8
  have hSome : SO (fun ρ' : Env [ReductionDsl.signalParsedT, argT] => P0 (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      (LRe (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) Bsome := by
    apply sessOK_by_env_local; intro ρ₀ hP₀
    rcases ρ₀ with _ | ⟨⟨⟨ver, rk, ctr, pctr⟩, ct, pq, ad?⟩, _ | ⟨⟨mk, adV, ⟨⟨ser, tag⟩, cSalt⟩⟩, _ | _⟩⟩
    have hsum : ct.length + pq.length +
        Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen ad? ≤ ser.length + 8 :=
      hP₀.2 _ rfl
    have hserSat : (aEnc ℓ Pt (.bytes 32) ser).length ≤ capQ := hP₀.1.2.2.1.1.2
    rw [aEnc_bytes_length] at hserSat
    let cCt := 9 * ct.length + 1; let cPq := 9 * pq.length + 1
    let cAd := 9 * Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen ad? + 1
    let ε₀ : AEnv [ReductionDsl.signalParsedT, argT] :=
      .cons (ofCaps capQ 0 0 ReductionDsl.signalHdrT, ((cCt + 2, cCt), ((cPq + 2, cPq), (cAd + 2, cAd))))
        (.cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capQ (maxWNat w), wireSaltCtShp capQ)) .nil)
    have hEnv₀ : EnvSat (aEnc ℓ Pt) ε₀
        (.cons ((ver, rk, ctr, pctr), ct, pq, ad?) (.cons (mk, adV, (ser, tag), cSalt) .nil)) := by
      refine ⟨⟨⟨sat_u8 (by omega) ver, sat_pk (by omega) rk, sat_u32 (by omega) ctr, sat_u32 (by omega) pctr⟩,
        ⟨by change (ct.length + 31) / 32 ≤ cCt + 2; omega, by rw [aEnc_bytes_length]⟩,
        ⟨by change (pq.length + 31) / 32 ≤ cPq + 2; omega, by rw [aEnc_bytes_length]⟩, ?_⟩, ⟨hP₀.1.1, hP₀.1.2.1, hP₀.1.2.2⟩, trivial⟩
      cases ad? with | none => exact trivial | some a => exact ⟨by change (a.length + 31) / 32 ≤ 9 * a.length + 1 + 2; omega, by rw [aEnc_bytes_length]; exact le_rfl⟩
    have hcSum : cCt + cPq + cAd ≤ capQ + 74 := by dsimp only [cCt, cPq, cAd]; omega
    exact (liftReE_sound (RH capQ opW) hHQ (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf)) ε₀
      (aeadKDecSomeBody_aOk (idOf := idOf) hw0 hBQ (by omega) (by omega) opW)).conseq
      (fun _ hp => hp.2 ▸ hEnv₀)
      (fun _ y _ _ => by cases y with | none => exact trivial | some p => exact sat_plain (by omega) p)
      (hBsome cCt cPq cAd (by omega) (by omega) (by omega) hcSum)
  exact (SessOK.liftReE_caseOpt (liftFsExpr (aeadKDecParseScrutExpr ℓ Pt C encT)) .none
    (liftFsExpr (aeadKDecSomeBodyExpr ℓ Pt C encT idOf))
    (aeadKDecExpr_parse_sessOK (I := I) (A := A) (Wd := Wd) hBQ opW hHQ capK)
    (SessOK.liftRe_ret (B := 0) .none rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _))
    hSome).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.zero_le _, le_rfl⟩) _)

@[expose] def aeadRDecOfKdBudget (capQ Bkd : ℕ) (opW : OpW) : ℕ :=
  let argT := Ty.prod BV256 (.prod slotAdT (wireSaltCtT (ℓ := ℓ) (Pt := Pt)))
  let vArg : Expr (atomicFsOps ℓ Pt C encT) [argT] argT := .var .zero
  let aSalt := saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd vArg))
  let condE : Expr (atomicFsOps ℓ Pt C encT) [argT] .bool := opPure ℓ Pt C encT .bv256Eq (.pair (Expr.snd (Expr.snd (Expr.snd vArg))) aSalt)
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] (.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))) :=
    opSym ℓ Pt C encT .deriveMsgKeys (.pair (Expr.fst vArg) (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit) (.some aSalt)))
  let argShp := ((capQ + 2, capQ), (slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w), wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
  aWorkL w (RH capQ opW) (.cons argShp .nil) (liftFsExpr condE) + (aWorkL w (RH capQ opW) (.cons argShp .nil) (liftFsExpr mksE) + Bkd)

theorem aeadRDecExpr_of_kd_sessOK {capK capQ u qR j Bkd : ℕ} (hKQ : capK ≤ capQ)
    (hBK : FsMultiRouterBudget w capK u ℓ qR j) (hBQ : FsMultiRouterBudget w capQ u ℓ qR j)
    (opW : OpW) (hHQ : (RH capQ opW).Sound I hw0 (aEnc ℓ Pt) A Wd)
    (hKd : AeadKDecSessOK idOf I hw0 A Wd capK capQ Bkd) :
    SO (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadRDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      (aeadRDecOfKdBudget (w := w) capQ Bkd opW) := by
  have hKlo := hBK.2.1
  let argT := Ty.prod BV256 (.prod slotAdT (wireSaltCtT (ℓ := ℓ) (Pt := Pt)))
  let mksT := Ty.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))
  let vArg : Expr (atomicFsOps ℓ Pt C encT) [argT] argT := .var .zero
  let aSalt := saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd vArg))
  let condE : Expr (atomicFsOps ℓ Pt C encT) [argT] .bool := opPure ℓ Pt C encT .bv256Eq (.pair (Expr.snd (Expr.snd (Expr.snd vArg))) aSalt)
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] mksT :=
    opSym ℓ Pt C encT .deriveMsgKeys (.pair (Expr.fst vArg) (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit) (.some aSalt)))
  let P0 : Env [argT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
    Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2
  let argShp := ((capQ + 2, capQ), (slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w), wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
  have hP0Q : ∀ ρ : Env [argT], P0 ρ → EnvSat (aEnc ℓ Pt) (.cons argShp .nil) ρ := fun ρ h => by
    rcases ρ with _ | ⟨⟨s, ad, ct⟩, _ | _⟩
    exact ⟨⟨⟨h.1.1.trans (Nat.add_le_add_right hKQ 2), h.1.2.trans hKQ⟩, h.2.1, h.2.2⟩, trivial⟩
  have hCond := (liftReE_sound (RH capQ opW) hHQ (liftFsExpr condE) (.cons argShp .nil) ⟨⟨trivial, trivial⟩, (asym_fixedEq hBQ opW).2.2.2.1 _⟩).conseq hP0Q (fun _ _ _ _ => trivial) le_rfl
  have hMks : SO P0 (LRe (liftFsExpr mksE)) (fun _ mks => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.1 ∧
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.2.1 ∧ Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) mks.2.2.1)
      (aWorkL w (RH capQ opW) (.cons argShp .nil) (liftFsExpr mksE)) :=
    (liftReE_sound (RH capQ opW) hHQ (liftFsExpr mksE) (.cons argShp .nil)
      ⟨⟨trivial, ⟨⟨trivial, ⟨kd_cap_fits_small hBQ (by have := hBQ.2.1; change 768 * 1 ≤ _; omega), hBQ.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩⟩, trivial⟩⟩, trivial⟩).conseq
      hP0Q (fun _ mks _ _ => ⟨sat_bv256 (by omega) mks.1, sat_bv256 (by omega) mks.2.1, sat_bv128 (by omega) mks.2.2.1⟩) le_rfl
  let pairE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, argT] (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) :=
    .pair (.pair (.pair (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero))))) (.fst (.snd (.var .zero)))) (.snd (.var (.succ .zero)))
  have hPair : SO (fun ρ : Env [mksT, argT] => P0 (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2.1 ∧ Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ).2.2.1)
      (LRe pairE) (fun _ pr => Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) pr.1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) pr.2.1 ∧ Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) pr.2.2) 0 :=
    SessOK.liftRe_ret (B := 0) pairE rfl (fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩)
      (fun ρ h _ => by rcases ρ with _ | ⟨mks, _ | ⟨⟨s, ad, ct⟩, _ | _⟩⟩; exact ⟨⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, h.1.2.1, h.1.2.2⟩) (fun _ _ _ => Nat.zero_le _)
  have hk := SessOK.liftReE_wkTop1 (Γ := [mksT, argT])
    (P := fun x : (Ty.prod (S := atomicSig ℓ Pt) derivedMsgKeysT (.prod slotAdT wireSaltCtT)).denote =>
      Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) x.1 ∧
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) x.2.1 ∧ Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) x.2.2)
    (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) hKd
  have hThen := SessOK.liftReE_letE (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
    (liftFsExpr mksE) (.letE pairE ((liftFsExpr (aeadKDecExpr ℓ Pt C encT idOf)).renameM renId1)) hMks
    (SessOK.liftReE_letE (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) pairE _ hPair
      (hk.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))
  exact (SessOK.liftReE_iteU (liftFsExpr condE) _ .none hCond hThen
    (SessOK.liftRe_ret (B := 0) .none rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [aeadRDecOfKdBudget]; rw [Nat.zero_add]; exact Nat.add_le_add_left (Nat.max_le.mpr ⟨le_rfl, Nat.zero_le _⟩) _)

end AsymMacros

/-! ### Explicit-Budget `slotKeyOfC`, `slotSaltEncC`, `slotSaltDecC` (Asym), & `slotOtccaImpl` -/

section SlotOtccaExplicit

variable {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "SOF" => SessOK w (aEnc ℓ Pt) Af Wdf
local notation "LRc" c:max => liftReC C K Dh encPt encT decT lam I0 hw0 c
local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I0 hw0 e

@[expose] def slotKeyBudget {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    (capK uMax qR Bs128 Bs256 : ℕ) (opW : OpW)
    (tailCtx : AEnv (mapPureCtx (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ)) : ℕ :=
  let findE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (BV256 :: saltSlotStAtomTy ℓ Pt :: mapPureCtx (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ)
      (.opt (.prod BV256 derivedMsgKeysT)) :=
    liftFsExpr (compilePureExpr (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
      (Expr.findB (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (2 * qR + 4)
        (.snd (.var (.succ .zero))) (CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (.var (.succ .zero)) (.fst (.var .zero)))))
  aWorkL w (RH capK opW) (.cons (capK + 2, capK) (.cons (saltSlotShp capK uMax (maxWNat w)) tailCtx)) findE + (Bs256 + Bs128 + Bs256)

omit [BitCodec Pt] in
private theorem liftNoQuery_sampMsgKey_eq' {Δ : List (Ty (atomicSig ℓ Pt))} :
    liftNoQuerySlotComp (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) .none .none
      (compWkTop1 (Γ := Δ) (sampleMsgKeyComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))) =
    liftFsCoinComp (sampleMsgKeyComp (Γ := .unit :: Δ) ℓ Pt C encT (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)) := rfl

private theorem slotKeyOfC_sessOK_le {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {capK uMax qR j Bbool Bs128 Bs256 : ℕ} (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : OpW) (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (tailCtx : AEnv (mapPureCtx (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ)) :
    ∃ Bkey : ℕ, Bkey ≤ slotKeyBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW tailCtx ∧
      ∀ u ≤ uMax,
        SOF (fun ρ : Env (BV256 :: saltSlotStAtomTy ℓ Pt :: mapPureCtx (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ) =>
            Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ) ∧
            SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl ρ)) ∧
            EnvSat (aEnc ℓ Pt) tailCtx (envTl (envTl ρ)))
          (LRc (liftNoQuerySlotComp .none .none (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC (Γ := Γ) C clampedProtoSignalCodec ℓ encT idOf 1 1 (2 * qR + 4)))))
          (fun ρ r => Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) r.1 ∧
            SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2 ∧ r.2.1 = (envHd (envTl ρ)).1) Bkey := by
  have hKlo := hBK.2.1
  have huMaxFit : Fits w (uMax + 1) := by
    have h4 := hBK.fits_nat; change (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w at h4
    have := Nat.le_mul_of_pos_right (uMax + 1) (show 0 < maxForwardJumps + 1 by omega); change uMax + 1 < 2 ^ w; omega
  let entryT : Ty (atomicSig ℓ Pt) := .prod BV256 derivedMsgKeysT
  let ΓT := mapPureCtx (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ
  let saltShp : Shp (BV256 (ℓ := ℓ) (Pt := Pt)) := (capK + 2, capK)
  let mkShp : Shp (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)) := ofCaps capK 0 0 derivedMsgKeysT
  let findE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT) (.opt entryT) :=
    liftFsExpr (compilePureExpr (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
      (Expr.findB (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (2 * qR + 4)
        (.snd (.var (.succ .zero))) (CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (.var (.succ .zero)) (.fst (.var .zero)))))
  obtain ⟨Bfind, hBfind_le, hFindS⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH capK opW) hHK findE (.cons saltShp (.cons (saltSlotShp capK uMax (maxWNat w)) tailCtx))
      ⟨hBK.fits_qSim, trivial, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, (asym_fixedEq hBK opW).2.2.2.1 _⟩⟩⟩)
  refine ⟨Bfind + (Bs256 + Bs128 + Bs256), Nat.add_le_add hBfind_le le_rfl, fun u hu => ?_⟩
  have hFind : SOF (fun ρ => Sat (aEnc ℓ Pt) BV256 saltShp (envHd ρ) ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl ρ)) ∧ EnvSat (aEnc ℓ Pt) tailCtx (envTl (envTl ρ)))
      (LRe findE) (fun _ o => Sat (aEnc ℓ Pt) (.opt entryT) (saltShp, mkShp) o) Bfind :=
    hFindS.conseq (fun ρ h => by rcases ρ with _ | ⟨salt, _ | ⟨st, ρt⟩⟩; exact ⟨h.1, sat_saltSlotShp_of_inv (h.2.1.mono le_rfl hu le_rfl), h.2.2⟩) (fun _ _ _ ho => ho) le_rfl
  have hSampCall : SOF (fun _ : Env (BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT) => True)
      (LRc (.bind (.ret .unit) (liftNoQuerySlotComp .none .none (compWkTop1 (sampleMsgKeyComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))))
      (fun _ mk => Sat (aEnc ℓ Pt) derivedMsgKeysT mkShp mk) (Bs256 + Bs128 + Bs256) := by
    rw [liftNoQuery_sampMsgKey_eq']
    have hUnit : SOF (fun _ : Env (BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT) => True) (LRc (.ret .unit)) (fun _ _ => True) 0 :=
      SessOK.liftRe_ret (B := 0) .unit rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)
    exact (SessOK.liftRe_bind (b := derivedMsgKeysT) (Qa := fun _ _ => True)
      (Qb := fun _ mk => Sat (aEnc ℓ Pt) derivedMsgKeysT mkShp mk) hUnit
      ((sampleMsgKeyComp_sessOK (by omega) hS.w128 hS.w256 hS.fit128 hS.fit256).conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hNoneCons : SOF (fun ρ : Env (derivedMsgKeysT :: BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT) =>
      (Sat (aEnc ℓ Pt) BV256 saltShp (envHd (envTl ρ)) ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl (envTl ρ)))) ∧ Sat (aEnc ℓ Pt) derivedMsgKeysT mkShp (envHd ρ))
      (LRc (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ .zero)))) (.cons (.pair (.var (.succ .zero)) (.var .zero)) (.snd (.var (.succ (.succ .zero)))))))))
      (fun ρ r => Sat (aEnc ℓ Pt) derivedMsgKeysT mkShp r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2 ∧ r.2.1 = (envHd (envTl (envTl ρ))).1) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨mk, _ | ⟨salt, _ | ⟨⟨ch, tbl⟩, ρt⟩⟩⟩
        have hlen : tbl.length ≤ u := hp.1.2.2.1
        exact ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial, lt_of_le_of_lt (show tbl.length + 1 ≤ uMax + 1 by omega) huMaxFit⟩)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨mk, _ | ⟨salt, _ | ⟨⟨ch, tbl⟩, ρt⟩⟩⟩
        have hlen : tbl.length ≤ u := hp.1.2.2.1
        exact ⟨hp.2, ⟨hp.1.2.1, show tbl.length + 1 ≤ u + 1 by omega, fun e he => by rcases List.mem_cons.mp he with rfl | hm; exact ⟨hp.1.1, hp.2⟩; exact hp.1.2.2.2 e hm⟩, rfl⟩)
      (fun _ _ _ => Nat.zero_le _)
  have hNone := (SessOK.liftRe_bind (b := .prod derivedMsgKeysT (saltSlotStAtomTy ℓ Pt))
    (Qb := fun (ρ : Env (BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT)) r => Sat (aEnc ℓ Pt) derivedMsgKeysT mkShp r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2 ∧ r.2.1 = (envHd (envTl ρ)).1)
    (hSampCall.conseq
      (P' := fun ρ : Env (BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT) =>
        Sat (aEnc ℓ Pt) BV256 saltShp (envHd ρ) ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl ρ)) ∧ EnvSat (aEnc ℓ Pt) tailCtx (envTl (envTl ρ)))
      (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)
    (hNoneCons.conseq (fun ρ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩) (fun _ _ _ h => h) le_rfl)).conseq
    (B' := Bs256 + Bs128 + Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hSome : SOF (fun ρ : Env (entryT :: BV256 :: saltSlotStAtomTy ℓ Pt :: ΓT) =>
      (Sat (aEnc ℓ Pt) BV256 saltShp (envHd (envTl ρ)) ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl (envTl ρ))) ∧ EnvSat (aEnc ℓ Pt) tailCtx (envTl (envTl (envTl ρ)))) ∧
      Sat (aEnc ℓ Pt) entryT (saltShp, mkShp) (envHd ρ))
      (LRc (.ret (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
      (fun ρ r => Sat (aEnc ℓ Pt) derivedMsgKeysT mkShp r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2 ∧ r.2.1 = (envHd (envTl (envTl ρ))).1) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by rcases ρ with _ | ⟨⟨s, mk⟩, _ | ⟨salt, _ | ⟨st, ρt⟩⟩⟩; dsimp only [envHd, envTl] at hp ⊢; exact ⟨hp.2.2, hp.1.2.1.mono le_rfl (by omega) le_rfl, rfl⟩) (fun _ _ _ => Nat.zero_le _)
  exact (SessOK.liftRe_caseOpt_any findE hFind (hNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) hSome).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotSaltEncBudget (capK uMax qR Bs128 Bs256 : ℕ) (opW : OpW) : ℕ :=
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let plShp : Shp (PlainT (ℓ := ℓ) (Pt := Pt)) := (capK + 2, capK)
  let Bke := aWorkL w (RH capK opW) (.cons (ofCaps capK 0 0 derivedMsgKeysT, (adShp, plShp)) .nil) (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf))
  slotKeyBudget (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)]) (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW (.cons (adShp, plShp) .nil) + (Bke + Bke)

private theorem slotSaltEncC_sessOK_le {capK uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (opW : OpW)
    (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Benc : ℕ, Benc ≤ slotSaltEncBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW ∧
      ∀ u ≤ uMax,
        SOF (fun ρ : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT PlainT] =>
            SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd ρ) ∧
            Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd (envTl ρ)).1 ∧
            Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd (envTl ρ)).2)
          (LRc (liftNoQuerySlotComp .none .none (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := []) C clampedProtoSignalCodec ℓ encT idOf 1 1 false (2 * qR + 4)))))
          (fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2) Benc := by
  let M := slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w); let plShp : Shp (PlainT (ℓ := ℓ) (Pt := Pt)) := (capK + 2, capK)
  obtain ⟨Bkey, hBkey_le, hKey⟩ := slotKeyOfC_sessOK_le (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)]) (idOf := idOf) hBK opW hHK hS (.cons (adShp, plShp) .nil)
  have hSaltM := saltOfSlotAdExpr_sessOK (w := w) (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capK := capK)
  obtain ⟨Bke, hBke_le, hKEncM⟩ := SessOK.opaqueB_le (aeadKEncExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) hBK opW hHK)
  refine ⟨Bkey + (Bke + Bke), Nat.add_le_add hBkey_le (Nat.add_le_add hBke_le hBke_le), fun u hu => ?_⟩
  let P0 : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT PlainT] → Prop := fun ρ =>
    SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd ρ) ∧ Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl ρ)).1 ∧ Sat (aEnc ℓ Pt) PlainT plShp (envHd (envTl ρ)).2
  let Qout : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT PlainT] → (Ty.prod (.opt wireSaltCtT) (saltSlotStAtomTy ℓ Pt)).denote → Prop := fun _ r =>
    Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2
  let ΓE0 : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) := [CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ, .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)]
  let ΓE2 : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) := .prod (.base .msgKey) (CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: ΓE0
  let rKeyT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (saltSlotStAtomTy ℓ Pt)
  let P2 : Env (rKeyT :: BV256 :: [saltSlotStAtomTy ℓ Pt, .prod slotAdT PlainT]) → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (envHd ρ).2 ∧
    Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl (envTl (envTl ρ)))).1 ∧ Sat (aEnc ℓ Pt) PlainT plShp (envHd (envTl (envTl (envTl ρ)))).2
  have hCond1 : SOF P0 (LRe (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))) (fun _ _ => True) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl (fun ρ _ _ => by rcases ρ with _ | ⟨⟨ch, _⟩, _⟩; cases ch <;> exact ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun ρ _ _ => by rcases ρ with _ | ⟨⟨ch, _⟩, _⟩; cases ch <;> exact Nat.zero_le _)
  have hThen1 : SOF (fun ρ => P0 ρ ∧ True) (LRc (.ret (.pair .none (.var .zero)))) Qout 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨st, _⟩; exact ⟨trivial, hp.1.1.mono le_rfl (Nat.le_succ u) le_rfl⟩) (fun _ _ _ => Nat.zero_le _)
  have hSalt : SOF (fun ρ => P0 ρ ∧ True) (LRe (liftFsExpr (compilePureExpr M (Γ := ΓE0) (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero)))))))
      (fun _ s => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) s) 0 :=
    SessOK.liftPureOp M (Γ := ΓE0) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.saltOf) (.fst (.var (.succ .zero))) hSaltM
      (SessOK.liftRe_ret (B := 0) (.fst (.var (.succ .zero))) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2.1) (fun _ _ _ => Nat.zero_le _)) (fun _ _ _ _ _ hy => hy) le_rfl
  have hCtExpr : SOF P2 (LRe (liftFsExpr (compilePureExpr M (Γ := ΓE2) (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero)))))))))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bke :=
    SessOK.liftPureOp M (Γ := ΓE2) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.enc) (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero))))))) hKEncM
      (SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩) (fun _ _ _ => Nat.zero_le _))
      (fun _ _ _ _ _ hy => hy) (by omega)
  have hLive : SOF (fun ρ => P2 ρ ∧ false = false)
      (LRe (liftFsExpr (compilePureExpr M (Γ := ΓE2) (.pair (.some (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero)))))))
        (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero)))))))) (.snd (.snd (.var .zero))))))))
      (fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2) (Bke + Bke) :=
    (SessOK.liftReE_pair _ _ (SessOK.liftReE_some _ hCtExpr)
      (SessOK.liftReE_pair _ _ (SessOK.liftReE_some _ (SessOK.liftReE_pair _ _
        (SessOK.liftRe_ret (B := 0) (P := P2) (Q := fun _ ad => Sat (aEnc ℓ Pt) slotAdT adShp ad) (.fst (.var (.succ (.succ (.succ .zero))))) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2.2.1) (fun _ _ _ => Nat.zero_le _)) hCtExpr))
        (SessOK.liftRe_ret (B := 0) (P := P2) (Q := fun ρ tbl => tbl = (envHd ρ).2.2) (.snd (.snd (.var .zero))) rfl (fun _ _ _ => trivial) (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => Nat.zero_le _)))).conseq
      (fun _ h => h.1)
      (fun ρ r hp hr => by
        rcases r with ⟨r1, ch', tbl'⟩; obtain ⟨ct1, hctEq, hct1⟩ := hr.1; obtain ⟨⟨p, hpEq, had, hct2⟩, htblEq⟩ := hr.2
        dsimp only at hctEq hpEq htblEq ⊢; rw [hctEq, hpEq, htblEq]; exact ⟨hct1, ⟨⟨had, hct2⟩, hp.1.2.1.2.1, hp.1.2.1.2.2⟩⟩) (by omega)
  have hCondFalse : SOF P2 (LRe (.bool false)) (fun _ b => b = false) 0 :=
    SessOK.liftRe_ret (B := 0) (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _)
  have hDead : SOF (fun ρ => P2 ρ ∧ true = false)
      (LRc (liftNoQuerySlotComp .none .none (compilePureComp M (Γ := ΓE2)
        (.bind (CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1 (.fst (.var (.succ (.succ (.succ .zero))))))
          (.ret (.pair (.some (.var .zero)) (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero))) (.snd (.snd (.var (.succ .zero)))))))))))
      (fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2) 0 :=
    sessOK_of_false (fun _ h => Bool.noConfusion h.2)
  have hIte2 := SessOK.liftRe_ite_any (.bool false) hCondFalse hDead hLive
  have hAfterSalt := SessOK.liftRe_bind (b := .prod (.opt wireSaltCtT) (saltSlotStAtomTy ℓ Pt))
    (Qb := fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2)
    ((hKey u hu).conseq (P' := fun ρ : Env (BV256 :: [saltSlotStAtomTy ℓ Pt, .prod slotAdT PlainT]) => (P0 (envTl ρ) ∧ True) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ))
      (fun ρ h => by rcases ρ with _ | ⟨s, _ | ⟨st, _ | ⟨am, _ | _⟩⟩⟩; exact ⟨h.2, h.1.1.1, ⟨h.1.1.2.1, h.1.1.2.2⟩, trivial⟩) (fun _ _ _ h => h) le_rfl)
    (hIte2.conseq (fun ρ h => ⟨h.2.1, h.2.2.1, h.1.1.1.2.1, h.1.1.1.2.2⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.liftRe_ite_any _ hCond1 hThen1 (SessOK.liftRe_bind (b := .prod (.opt wireSaltCtT) (saltSlotStAtomTy ℓ Pt))
    (Qb := fun _ r => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2) hSalt hAfterSalt)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotSaltDecOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ) (opW : OpW) : ℕ :=
  let adShpK := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w); let ctShpK := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capK
  let adShpQ := slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w); let ctShpQ := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ
  let BeqS := aWorkL w (RH capK opW) (.cons ((capK + 2, capK), (capK + 2, capK)) .nil) (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  let BeqA := aWorkL w (RH capQ opW) (.cons (adShpK, adShpQ) .nil) (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  let BeqC := aWorkL w (RH capQ opW) (.cons (ctShpK, ctShpQ) .nil) (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  let Bkey := slotKeyBudget (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)]) (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW (.cons (adShpQ, ctShpQ) .nil)
  BeqS + (BeqS + (BeqA + BeqC)) + (Bkey + Bkd)

private theorem slotSaltDecC_of_kd_sessOK_le {capK capQ uMax qR j Bbool Bs128 Bs256 Bkd0 : ℕ}
    (hKQ : capK ≤ capQ) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : OpW) (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) (hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK capQ Bkd0) :
    ∃ Bdec : ℕ, Bdec ≤ slotSaltDecOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd0 opW ∧
      ∀ (nf : Bool) (u : ℕ), u ≤ uMax →
        SOF (fun ρ : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT] =>
            SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd ρ) ∧
            Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd (envTl ρ)).1 ∧
            Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd (envTl ρ)).2)
          (LRc (liftNoQuerySlotComp .none .none (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := []) C clampedProtoSignalCodec ℓ encT idOf 1 1 nf false (2 * qR + 4)))))
          (fun _ r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2) Bdec := by
  have hKlo := hBK.2.1; let M := slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
  let adShpK := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w); let ctShpK := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capK
  let adShpQ := slotAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w); let ctShpQ := wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ
  obtain ⟨Bkey, hBkey_le, hKey⟩ := slotKeyOfC_sessOK_le (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)]) (idOf := idOf) hBK opW hHK hS (.cons (adShpQ, ctShpQ) .nil)
  have hSaltMK := saltOfSlotAdExpr_sessOK (w := w) (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capK := capK)
  have hSaltMQ : SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT adShpQ (envHd ρ)) (LRe (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))) (fun _ s => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) s) 0 :=
    (saltOfSlotAdExpr_sessOK (w := w) (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capK := capQ)).conseq (fun _ h => h) (fun _ s _ _ => sat_bv256 (by omega) s) le_rfl
  obtain ⟨BeqS, hBeqS_le, hEqSaltM⟩ := SessOK.opaqueB_le (eqSaltExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) hBK opW hHK)
  obtain ⟨BeqA, hBeqA_le, hEqAdM⟩ := SessOK.opaqueB_le (eqSlotAdExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) hKQ hBQ opW hHQ)
  obtain ⟨BeqC, hBeqC_le, hEqCtM⟩ := SessOK.opaqueB_le (eqWireSaltCtExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) hKQ hBQ opW hHQ)
  obtain ⟨Bkd, hBkd_le, hKDecM⟩ := SessOK.opaqueB_le hKd
  refine ⟨BeqS + (BeqS + (BeqA + BeqC)) + (Bkey + Bkd),
    Nat.add_le_add (Nat.add_le_add hBeqS_le (Nat.add_le_add hBeqS_le (Nat.add_le_add hBeqA_le hBeqC_le))) (Nat.add_le_add hBkey_le hBkd_le),
    fun nf u hu => ?_⟩
  let P0 : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT] → Prop := fun ρ =>
    SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd ρ) ∧ Sat (aEnc ℓ Pt) slotAdT adShpQ (envHd (envTl ρ)).1 ∧ Sat (aEnc ℓ Pt) wireSaltCtT ctShpQ (envHd (envTl ρ)).2
  let Qout : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT] → (Ty.prod (.opt PlainT) (saltSlotStAtomTy ℓ Pt)).denote → Prop := fun _ r =>
    Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2
  have hNoneRet : ∀ (P' : Env [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT] → Prop), (∀ ρ, P' ρ → P0 ρ) →
      SOF P' (LRc (.ret (.pair .none (.var .zero)))) Qout 0 := fun P' himp =>
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨st, _⟩; exact ⟨trivial, (himp _ hp).1.mono le_rfl (Nat.le_succ u) le_rfl⟩) (fun _ _ _ => Nat.zero_le _)
  let ΓD0 : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) := [CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ, .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)]
  let ΓDs : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) := CryptoGames.Ratchet.LibsignalInst.Costed.chalPairTy (Pt := Pt) ℓ :: ΓD0
  let ΓD2 : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) := .prod (.base .msgKey) (CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: ΓD0
  let chalPairT : Ty (atomicSig ℓ Pt) := .prod slotAdT wireSaltCtT
  let Ps : Env (chalPairT :: [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT]) → Prop := fun ρ' => P0 (envTl ρ') ∧ Sat (aEnc ℓ Pt) (.opt chalPairT) (adShpK, ctShpK) (some (envHd ρ'))
  have hSaltA : SOF P0 (LRe (liftFsExpr (compilePureExpr M (Γ := ΓD0) (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero)))))))
      (fun _ s => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) s) 0 :=
    SessOK.liftPureOp M (Γ := ΓD0) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.saltOf) (.fst (.var (.succ .zero))) hSaltMQ
      (SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2.1) (fun _ _ _ => Nat.zero_le _)) (fun _ _ _ _ _ hy => hy) le_rfl
  have hGuard1 : SOF P0 (LRe (liftFsExpr (compilePureExpr M (Γ := ΓD0) (.not (CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (.snd (.snd (.var (.succ .zero)))) (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))))) (fun _ _ => True) BeqS :=
    (SessOK.liftReE_not _ (SessOK.liftPureOp M (Γ := ΓD0) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.eqSalt)
      (.pair (.snd (.snd (.var (.succ .zero)))) (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))) hEqSaltM
      (SessOK.liftReE_pair _ _ (SessOK.liftRe_ret (B := 0) (P := P0) (.snd (.snd (.var (.succ .zero)))) rfl (fun _ _ _ => trivial) (fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, s⟩, _⟩⟩; exact sat_bv256 (by omega) s) (fun _ _ _ => Nat.zero_le _)) hSaltA)
      (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hChalOpt : SOF P0 (LRe (.fst (.var .zero))) (fun _ o => Sat (aEnc ℓ Pt) (.opt chalPairT) (adShpK, ctShpK) o) 0 :=
    SessOK.liftRe_ret (B := 0) (.fst (.var .zero)) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact (sat_saltSlotShp_of_inv hp.1).1) (fun _ _ _ => Nat.zero_le _)
  have hFls : SOF (fun ρ => P0 ρ ∧ Sat (aEnc ℓ Pt) (.opt chalPairT) (adShpK, ctShpK) none) (LRe (.bool false)) (fun _ _ => True) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)
  have hBoolConst : ∀ b : Bool, SOF P0 (LRe (.bool b)) (fun _ _ => True) 0 := fun b =>
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)
  have hEqChal : SOF P0 (LRe (liftFsExpr (compilePureExpr M (Γ := ΓD0) (CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))))))) (fun _ _ => True) (BeqA + BeqC) :=
    (SessOK.liftReE_caseOpt _ _ _ hChalOpt hFls ((SessOK.liftReE_and _ _
      (SessOK.liftPureOp M (Γ := ΓDs) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.eqAD) (.pair (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))) hEqAdM
        (SessOK.liftRe_ret (B := 0) (P := Ps) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.2.1, hp.1.2.1⟩) (fun _ _ _ => Nat.zero_le _)) (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)
      (SessOK.liftPureOp M (Γ := ΓDs) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.eqC) (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))) hEqCtM
        (SessOK.liftRe_ret (B := 0) (P := Ps) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.2.2, hp.1.2.2⟩) (fun _ _ _ => Nat.zero_le _)) (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hGuard2 : SOF (fun ρ => P0 ρ ∧ True) (LRe (liftFsExpr (compilePureExpr M (Γ := ΓD0) (if nf then
        CryptoGames.Ratchet.LibsignalInst.Costed.orE C clampedProtoSignalCodec ℓ encT idOf 1
          (CryptoGames.Ratchet.LibsignalInst.Costed.orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool false)
            (.not (CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))
              (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ (.succ .zero))))))))
          (CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))))
      else CryptoGames.Ratchet.LibsignalInst.Costed.orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool false)
          (CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))))))) (fun _ _ => True) (BeqS + (BeqA + BeqC)) := by
    cases nf with
    | false => exact (SessOK.liftReE_iteU _ _ _ (hBoolConst false) (hBoolConst true) hEqChal).conseq (fun _ h => h.1) (fun _ _ _ h => h) (by omega)
    | true =>
      have hEqS2 : SOF Ps (LRe (liftFsExpr (compilePureExpr M (Γ := ΓDs) (CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1
          (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ (.succ .zero)))))
          (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))))))) (fun _ _ => True) BeqS :=
        SessOK.liftPureOp M (Γ := ΓDs) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.eqSalt) _ hEqSaltM
          (SessOK.liftReE_pair _ _
            (SessOK.liftPureOp M (Γ := ΓDs) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.saltOf) (.fst (.var (.succ (.succ .zero)))) hSaltMQ
              (SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.2.1) (fun _ _ _ => Nat.zero_le _)) (fun _ _ _ _ _ hy => hy) le_rfl)
            (SessOK.liftPureOp M (Γ := ΓDs) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.saltOf) (.fst (.var .zero)) hSaltMK
              (SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.1) (fun _ _ _ => Nat.zero_le _)) (fun _ _ _ _ _ hy => hy) le_rfl))
          (fun _ _ _ _ _ _ => trivial) (by omega)
      exact (SessOK.liftReE_iteU _ _ _ (SessOK.liftReE_iteU _ _ _ (hBoolConst false) (hBoolConst true)
        ((SessOK.liftReE_not _ (SessOK.liftReE_caseOpt _ _ _ hChalOpt hFls hEqS2)).conseq (B' := BeqS) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))
        (hBoolConst true) hEqChal).conseq (fun _ h => h.1) (fun _ _ _ h => h) (by omega)
  let rKeyT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (saltSlotStAtomTy ℓ Pt)
  let P2 : Env (rKeyT :: BV256 :: [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT]) → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (envHd ρ).2 ∧
    Sat (aEnc ℓ Pt) slotAdT adShpQ (envHd (envTl (envTl (envTl ρ)))).1 ∧ Sat (aEnc ℓ Pt) wireSaltCtT ctShpQ (envHd (envTl (envTl (envTl ρ)))).2
  have hDecRet : SOF P2
      (LRe (liftFsExpr (compilePureExpr M (Γ := ΓD2) (.pair (CryptoGames.Ratchet.LibsignalInst.Costed.decKE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero)))))) (.snd (.var .zero))))))
      (fun _ r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2) Bkd :=
    (SessOK.liftReE_pair _ _
      (SessOK.liftPureOp M (Γ := ΓD2) (Sum.inl CryptoGames.OTCCA.Costed.OtccaOp.dec) (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero))))))) hKDecM
        (SessOK.liftRe_ret (B := 0) (P := P2) _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩) (fun _ _ _ => Nat.zero_le _))
        (fun _ _ _ _ _ hy => hy) (Nat.zero_add _).le)
      (SessOK.liftRe_ret (B := 0) (P := P2) (.snd (.var .zero)) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.1) (fun _ _ _ => Nat.zero_le _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hAfterSalt := SessOK.liftRe_bind (b := .prod (.opt PlainT) (saltSlotStAtomTy ℓ Pt))
    (Qb := fun _ r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2)
    ((hKey u hu).conseq (P' := fun ρ : Env (BV256 :: [saltSlotStAtomTy ℓ Pt, .prod slotAdT wireSaltCtT]) => ((P0 (envTl ρ) ∧ True) ∧ True) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ))
      (fun ρ h => by rcases ρ with _ | ⟨s, _ | ⟨st, _ | ⟨ae, _ | _⟩⟩⟩; exact ⟨h.2, h.1.1.1.1, ⟨h.1.1.1.2.1, h.1.1.1.2.2⟩, trivial⟩) (fun _ _ _ h => h) le_rfl)
    (hDecRet.conseq (fun ρ h => ⟨h.2.1, h.2.2.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2⟩) (fun _ _ _ h => h) le_rfl)
  have hElse2 := SessOK.liftRe_bind (b := .prod (.opt PlainT) (saltSlotStAtomTy ℓ Pt))
    (Qb := fun _ r => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) r.1 ∧ SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) r.2)
    (hSaltA.conseq (P' := fun ρ => (P0 ρ ∧ True) ∧ True) (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl) hAfterSalt
  exact (SessOK.liftRe_ite_any _ hGuard1 (hNoneRet _ (fun _ h => h.1))
    (SessOK.liftRe_ite_any _ hGuard2 (hNoneRet _ (fun _ h => h.1.1)) hElse2)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def slotOtccaAsymDomSat (capK capQ maxNat : ℕ) : (g : OTCCATag) → ((slotOtccaTargetIface ℓ Pt).dom g).denote → Prop
  | .enc, (ad, m) => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK maxNat) ad ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m
  | .dec, (ad, ct) => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ maxNat) ad ∧ Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) ct

@[expose] def slotOtccaOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ) (opW : OpW) : OTCCATag → ℕ
  | .enc => slotSaltEncBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW
  | .dec => slotSaltDecOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW

@[expose] def slotOtccaAsymBudget (capK capQ uMax qR Bs128 Bs256 : ℕ) (opW : OpW) : OTCCATag → ℕ :=
  slotOtccaOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 (aeadKDecAsymBudget (idOf := idOf) (w := w) capQ opW) opW

private theorem slotOtcca_tget_tset_aux {arg2 out1 : Ty (atomicSig ℓ Pt)} {capK u B : ℕ}
    {Parg : (Ty.prod slotAdT arg2).denote → Prop} {Qout : out1.denote → Prop}
    {stepC : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I0) [saltSlotStAtomTy ℓ Pt, .prod slotAdT arg2] (.prod out1 (saltSlotStAtomTy ℓ Pt))}
    (hStep0 : SOF (fun ρ => SaltSlotInv capK u (maxWNat w) (envHd ρ) ∧ Parg (envHd (envTl ρ))) (LRc stepC)
      (fun _ r => Qout r.1 ∧ SaltSlotInv capK (u + 1) (maxWNat w) r.2) B) :
    SOF (fun ρ : Env [.prod slotAdT arg2, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        Parg (envHd ρ) ∧ ∀ idx, SaltSlotInv capK u (maxWNat w) (envHd (envTl ρ) idx))
      (LRc (.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
        (.bind (stepC.renameM renId2)
          (.ret (.pair (.fst (.var .zero)) (.tset (.var (.succ (.succ (.succ .zero)))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
      (fun _ r => Qout r.1 ∧ ∀ idx, SaltSlotInv capK (u + 1) (maxWNat w) (r.2 idx)) B := by
  have hGet : SOF (fun ρ : Env [.prod slotAdT arg2, .tbl (saltSlotStAtomTy ℓ Pt)] => Parg (envHd ρ) ∧ ∀ idx, SaltSlotInv capK u (maxWNat w) (envHd (envTl ρ) idx))
      (LRc (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))) (fun _ s => SaltSlotInv capK u (maxWNat w) s) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨x, _ | ⟨tbl, _⟩⟩; exact hp.2 x.1.1) (fun _ _ _ => Nat.zero_le _)
  have hStep := (SessOK.liftRe_renId2 (P := fun s (x : (Ty.prod slotAdT arg2).denote) => SaltSlotInv capK u (maxWNat w) s ∧ Parg x)
      (Q := fun _ _ (r : (Ty.prod out1 (saltSlotStAtomTy ℓ Pt)).denote) => Qout r.1 ∧ SaltSlotInv capK (u + 1) (maxWNat w) r.2)
      (Γ := [.tbl (saltSlotStAtomTy ℓ Pt)]) hStep0).conseq
    (P' := fun ρ : Env (saltSlotStAtomTy ℓ Pt :: [.prod slotAdT arg2, .tbl (saltSlotStAtomTy ℓ Pt)]) =>
      (Parg (envHd (envTl ρ)) ∧ ∀ idx, SaltSlotInv capK u (maxWNat w) (envHd (envTl (envTl ρ)) idx)) ∧ SaltSlotInv capK u (maxWNat w) (envHd ρ))
    (fun _ h => ⟨h.2, h.1.1⟩) (fun _ _ _ h => h) le_rfl
  have hSet : SOF (fun ρ : Env (Ty.prod out1 (saltSlotStAtomTy ℓ Pt) :: saltSlotStAtomTy ℓ Pt :: [.prod slotAdT arg2, .tbl (saltSlotStAtomTy ℓ Pt)]) =>
        ((Parg (envHd (envTl (envTl ρ))) ∧ ∀ idx, SaltSlotInv capK u (maxWNat w) (envHd (envTl (envTl (envTl ρ))) idx)) ∧ SaltSlotInv capK u (maxWNat w) (envHd (envTl ρ))) ∧
        Qout (envHd ρ).1 ∧ SaltSlotInv capK (u + 1) (maxWNat w) (envHd ρ).2)
      (LRc (.ret (.pair (.fst (.var .zero)) (.tset (.var (.succ (.succ (.succ .zero)))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))
      (fun _ r => Qout r.1 ∧ ∀ idx, SaltSlotInv capK (u + 1) (maxWNat w) (r.2 idx)) 0 :=
    SessOK.liftRe_ret (B := 0) _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨r0, s'⟩, _ | ⟨s0, _ | ⟨x, _ | ⟨tbl, _⟩⟩⟩⟩; dsimp only [envHd, envTl] at hp
        refine ⟨hp.2.1, fun idx => ?_⟩; change SaltSlotInv capK (u + 1) (maxWNat w) (if idx = x.1.1 then s' else tbl idx)
        split_ifs
        · exact hp.2.2
        · exact (hp.1.1.2 idx).mono le_rfl (by omega) le_rfl) (fun _ _ _ => Nat.zero_le _)
  exact (SessOK.liftRe_bind hGet (SessOK.liftRe_bind hStep hSet)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem slotOtccaImpl_of_kd_sessOK_le {capK capQ uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    (hKQ : capK ≤ capQ) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : OpW) (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) (hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK capQ Bkd) :
    ∃ Botcca : OTCCATag → ℕ,
      (∀ g, Botcca g ≤ slotOtccaOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW g) ∧
      ∀ (g : OTCCATag) (nf : Bool) (u : ℕ), u ≤ uMax →
        SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)] =>
            slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capQ (maxWNat w) g (envHd ρ) ∧
            ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl ρ) idx))
          (LRc (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) g))
          (fun _ r => SlotOtccaSessOK.slotOtccaCodSat (ℓ := ℓ) (Pt := Pt) capK g r.1 ∧
            ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (r.2 idx)) (Botcca g) := by
  obtain ⟨Benc, hBenc_le, hEnc⟩ := slotSaltEncC_sessOK_le (idOf := idOf) hBK opW hHK hS
  obtain ⟨Bdec, hBdec_le, hDec⟩ := slotSaltDecC_of_kd_sessOK_le (idOf := idOf) hKQ hBK hBQ opW hHK hHQ hS hKd
  refine ⟨fun | .enc => Benc | .dec => Bdec, fun | .enc => hBenc_le | .dec => hBdec_le, fun g nf u hu => ?_⟩
  cases g with
  | enc => exact slotOtcca_tget_tset_aux ((hEnc u hu).conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)
  | dec => exact slotOtcca_tget_tset_aux ((hDec nf u hu).conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)

theorem slotOtccaImpl_asym_sessOK_le {capK capQ uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hKQ : capK ≤ capQ) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : OpW) (hHK : (RH capK opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Botcca : OTCCATag → ℕ,
      (∀ g, Botcca g ≤ slotOtccaAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 opW g) ∧
      ∀ (g : OTCCATag) (nf : Bool) (u : ℕ), u ≤ uMax →
        SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)] =>
            slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capQ (maxWNat w) g (envHd ρ) ∧
            ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (envHd (envTl ρ) idx))
          (LRc (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) g))
          (fun _ r => SlotOtccaSessOK.slotOtccaCodSat (ℓ := ℓ) (Pt := Pt) capK g r.1 ∧
            ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (r.2 idx)) (Botcca g) :=
  slotOtccaImpl_of_kd_sessOK_le (idOf := idOf) hKQ hBK hBQ opW hHK hHQ hS
    (aeadKDecExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) hKQ hBK hBQ opW hHQ)

/-! ### Pure `HybridCosted` Expression Certificates (`findInTransitBody`, `anyInTransitBody`, `removeFromTransitBody`) -/

abbrev HybHsAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (CryptoGames.FSAEAD.Thm5.Costed.hsTy (CK := BitVec 256) (MK := BitVec 256)
      (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt))

abbrev HybRecAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .nat (.prod fig8PubAdT (.prod PlainT (.prod .nat wireSaltCtT)))

abbrev findInTransitAtomE (qSim : ℕ) :
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] (.opt (HybRecAtomTy ℓ Pt)) :=
  liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 qSim))

abbrev anyInTransitAtomE (qSim : ℕ) :
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] .bool :=
  liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 qSim))

@[expose] def findInTransitAsymBudget (capK capQ uMax qR : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RH capQ opW) (.cons (hybHsShp capK uMax (maxWNat w), (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (findInTransitAtomE (idOf := idOf) (2 * qR + 4))

@[expose] def anyInTransitAsymBudget (capK capQ uMax qR : ℕ) (opW : OpW) : ℕ :=
  aWorkL w (RH capQ opW) (.cons (hybHsShp capK uMax (maxWNat w), (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (anyInTransitAtomE (idOf := idOf) (2 * qR + 4))

omit [BitCodec Pt] [SampleableType Pt] in
private theorem recMatches_aOk {capK capQ uMax qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW) :
    let qryShp := (fig8PubAdShp (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w), (maxWNat w, wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
    (aExprL w (RH capQ opW) (.cons (hybRecShp capK (maxWNat w)) (.cons qryShp (.cons (hybHsShp capK uMax (maxWNat w), qryShp) .nil)))
      (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.recMatchesE
          (Γ := [.prod (CryptoGames.FSAEAD.Thm5.Costed.hsTy (CK := BitVec 256) (MK := BitVec 256)
              (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)) (.prod (.base .ad) (.prod .nat (.base .ct)))])
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)))).2 := by
  have hfe := asym_fixedEq (capN := maxWNat w) hBQ opW
  exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hfe.2.2.2.2 _⟩⟩⟩,
       ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, hfe.2.1 _⟩,
        ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
         ⟨⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
           asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩,
      ⟨⟨⟨trivial, trivial⟩, asym_bytesEq32 hBQ opW _ _ (by change capK + 2 ≤ _; omega) (by change capQ + 2 ≤ _; omega)⟩,
       ⟨⟨⟨trivial, trivial⟩, hfe.2.2.1 _⟩, ⟨⟨trivial, trivial⟩, hfe.2.2.2.1 _⟩⟩⟩⟩⟩⟩⟩

theorem findInTransitBody_asym_sessOK {capK capQ uMax qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW) (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    SOF (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (findInTransitAtomE (idOf := idOf) (2 * qR + 4)))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt (HybRecAtomTy ℓ Pt)) (hybRecShp capK (maxWNat w)) o)
      (findInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW) :=
  (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH capQ opW) hHQ (findInTransitAtomE (idOf := idOf) (2 * qR + 4))
    (.cons (hybHsShp capK uMax (maxWNat w), (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (by change True ∧ Fits w (2 * qR + 4) ∧ True ∧ _; exact ⟨trivial, hBQ.fits_qSim, trivial, recMatches_aOk (idOf := idOf) hKQ hBQ opW⟩)).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨hs0, ad, ct⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩) (fun _ _ _ ho => ho) le_rfl

theorem anyInTransitBody_asym_sessOK {capK capQ uMax qR j : ℕ} (hKQ : capK ≤ capQ)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j) (opW : OpW) (hHQ : (RH capQ opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    SOF (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2.2)
      (LRe (anyInTransitAtomE (idOf := idOf) (2 * qR + 4))) (fun _ _ => True)
      (anyInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW) :=
  (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH capQ opW) hHQ (anyInTransitAtomE (idOf := idOf) (2 * qR + 4))
    (.cons (hybHsShp capK uMax (maxWNat w), (fig8PubAdShp capQ (maxWNat w), (maxWNat w, wireSaltCtShp capQ))) .nil)
    (by change True ∧ Fits w (2 * qR + 4) ∧ True ∧ _; exact ⟨trivial, hBQ.fits_qSim, trivial, recMatches_aOk (idOf := idOf) hKQ hBQ opW⟩)).conseq
    (fun ρ h => by rcases ρ with _ | ⟨⟨hs0, ad, ct⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩) (fun _ _ _ _ => trivial) le_rfl

private theorem foldr_filter_length_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.foldr (fun x acc => if p x then x :: acc else acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
    have ih := foldr_filter_length_le p xs; dsimp only [List.foldr, List.length]
    split_ifs <;> [exact Nat.succ_le_succ ih; exact le_trans ih (Nat.le_succ _)]

private theorem mem_foldr_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {y : α}, y ∈ xs.foldr (fun x acc => if p x then x :: acc else acc) [] → y ∈ xs
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, y, h => by
    dsimp only [List.foldr] at h; split_ifs at h
    · rcases List.mem_cons.mp h with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem x (mem_foldr_filter p hm)
    · exact List.mem_cons_of_mem x (mem_foldr_filter p h)

theorem removeFromTransitBody_sessOK {capK u uMax qR j : ℕ} (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    SOF (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (LRe (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ hs' => ∀ sl, HybSessInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) ((envHd ρ).1, sl) →
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (hs', sl)) 0 := by
  have hqSim1Fit : Fits w ((2 * qR + 4) + 1) := by
    have h4 := hBK.fits_nat; change (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w at h4; change (2 * qR + 4) + 1 < 2 ^ w; omega
  have hDropFit : ∀ {α : Type} (p : α → Bool) (xs : List α) (k : ℕ),
      Fits w ((((xs.take (2 * qR + 4)).drop (k + 1)).foldr (fun y acc => if p y then y :: acc else acc) []).length + 1) := fun p xs k =>
    lt_of_le_of_lt (Nat.succ_le_succ ((foldr_filter_length_le p _).trans (by simp only [List.length_drop, List.length_take]; omega))) hqSim1Fit
  refine SessOK.liftRe_ret (B := 0) _ (liftQFree_of_noOpsB _ rfl)
    (fun ρ _ _ => by
      rcases ρ with _ | ⟨⟨⟨⟨⟨⟨b, ls⟩, ⟨corrAt, rIdx⟩⟩, ⟨ended, win, lf⟩⟩, ⟨⟨inTr, chs⟩, ⟨⟨nK, keysT⟩, ⟨corrK, sk⟩⟩⟩⟩, i0⟩, _ | _⟩
      refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial, trivial⟩⟩, ⟨⟨?_, ?_⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩
      · refine ⟨hBK.fits_qSim, trivial, trivial, fun k _ _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split_ifs
        · exact ⟨trivial, trivial, hDropFit (fun (y : (HybRecAtomTy ℓ Pt).denote) => !(decide (y.1 = i0))) inTr k⟩
        · exact trivial
      · refine ⟨hBK.fits_qSim, trivial, trivial, fun k _ _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split_ifs
        · exact ⟨trivial, trivial, hDropFit (fun (y : ℕ) => !(decide (y = i0))) chs k⟩
        · exact trivial)
    (fun ρ _ _ sl hInv => by
      rcases ρ with _ | ⟨⟨⟨⟨⟨⟨b, ls⟩, ⟨corrAt, rIdx⟩⟩, ⟨ended, win, lf⟩⟩, ⟨⟨inTr, chs⟩, ⟨⟨nK, keysT⟩, ⟨corrK, sk⟩⟩⟩⟩, i0⟩, _ | _⟩
      rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      exact ⟨h1, h2, h3, h4, h5,
        ((foldr_filter_length_le (fun (y : (HybRecAtomTy ℓ Pt).denote) => !(decide (y.1 = i0))) (inTr.take (2 * qR + 4))).trans (List.length_take_le' _ _)).trans h6,
        ((foldr_filter_length_le (fun (y : ℕ) => !(decide (y = i0))) (chs.take (2 * qR + 4))).trans (List.length_take_le' _ _)).trans h7,
        fun r hr => h8 r (List.mem_of_mem_take (mem_foldr_filter (fun (y : (HybRecAtomTy ℓ Pt).denote) => !(decide (y.1 = i0))) hr)),
        fun c hc => h9 c (List.mem_of_mem_take (mem_foldr_filter (fun (y : ℕ) => !(decide (y = i0))) hc)), h10, h11, h12⟩)
    (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)

end SlotOtccaExplicit

end PureAndSlotAsym

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym
