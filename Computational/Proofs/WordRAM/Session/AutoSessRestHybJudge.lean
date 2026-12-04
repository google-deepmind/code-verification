/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import HybSrcOps, HybSrcTy, liftCallC_real, liftCallC_slot, and SessOK/SubstOK types appear in exported HybJudge signatures
import Computational.Proofs.WordRAM.Session.AutoSessRestRouter
import Computational.Proofs.WordRAM.Session.RedFSAuthBody

/-!
# Unified `real`/`slot` `HybJudge` Combinator Engine (`AutoSessRestHybJudge`)

**Not trusted.** Shard-internal proof-compression engine unifying `SessOK` over
`liftFsCoinComp (compilePureComp prgZeroMacroBundle _)` (`realHybJudge`, `St := PUnit`)
and wire-only `SubstOK` over `liftFsSlotComp (compilePureComp multiMacroBundle _)`
(`slotHybJudge`, `St := (.tbl (saltSlotStAtomTy ℓ Pt)).denote`).

`HybJudge` is parameterized abstractly over `(ExprOK, OK, CallBodyOK, NoLoop)` as a `Prop`-valued
structure, keeping `reSampI`/`prgZeroMacroBundle`/`SessOK` completely out of the structure
elaboration so both this module and all downstream `RouterQuerySessOK*` callers stay ultra-fast.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface OTCCATag Ty Var atomicFig8Ops atomicSessionOps atomicSig
  fsaeadHeaderIface slotOtccaTargetIface unifSamplers)

namespace Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge

open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr sampleIdealComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 exprWk1_eval liftBaseSamp liftEnv1 liftEnvFst liftFsCoinComp
  liftFsExpr liftFsSlotComp renId1 saltSlotStAtomTy slotOtccaImpl)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestRouter (SessOK.liftReE_substWire
  castCoinToSlot noZeroLoop substOK_of_real_coinComp)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_bind)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_caseSum_any SessOK.liftRe_ite_any)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst isWireOnly_renameM)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (SessOK.liftRe_ret_pure noOpsB
  pureBoundE)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSrcOps HybSrcTy
  SessOK.liftCallC_real SessOK.liftRe_ret_noOps SubstOK.liftCallC_slot
  noOpsB_liftFsExpr_compilePureExpr pureBoundE_liftFsExpr_compilePureExpr)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (compilePureExpr_multi_eq_prgZero
  envTopFst isWireOnly_envTopFst noMLoopsB)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair SubstOK.caseOptE
  SubstOK.caseSumE SubstOK.iteE SubstOK.retE)

section HybJudgeAbstract

/-- `Prop`-valued compositional judgment rules over `(ExprOK, OK, CallBodyOK, NoLoop)`, abstracting
both `real` (`SessOK` on `prgZeroMacroBundle` + `liftFsCoinComp`, `St := PUnit`) and `slot`
(wire-only `SubstOK` on `multiMacroBundle` + `liftFsSlotComp`, `St := (.tbl (saltSlotStAtomTy ℓ Pt)).denote`). -/
structure HybJudge {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    (I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src)
    (St : Type)
    (ExprOK : ∀ {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt},
      (Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop) →
      Expr (HybSrcOps ℓ Pt C encT idOf) Γ t →
      (Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → Prop) →
      ℕ → Prop)
    (OK : ∀ {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt},
      (Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop) →
      Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t →
      (Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → St → Prop) →
      ℕ → Prop)
    (CallBodyOK : ∀ {dom cod : HybSrcTy ℓ Pt},
      ((mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → St → Prop) →
      Comp (HybSrcOps ℓ Pt C encT idOf) I_src [dom] cod →
      ((mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote →
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → St → Prop) →
      ℕ → Prop)
    (NoLoop : ∀ {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt},
      Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t → Prop) : Prop where
  conseq : ∀ {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    {P P' : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
    {c : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t}
    {Q Q' : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → St → Prop}
    {B B' : ℕ},
    OK P c Q B →
    (∀ ρ s, P' ρ s → P ρ s) →
    (∀ ρ y s s', P' ρ s → Q ρ y s' → Q' ρ y s') →
    B ≤ B' → OK P' c Q' B'
  ret_expr : ∀ {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ t)
    {Pe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
    {Qe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → Prop}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → St → Prop}
    {B : ℕ},
    ExprOK Pe e Qe B →
    (∀ ρ s, P ρ s → Pe ρ) →
    (∀ ρ y s, P ρ s → Qe ρ y → Q ρ y s) →
    OK P (.ret e) Q B
  bind : ∀ {Γ : List (HybSrcTy ℓ Pt)} {a b : HybSrcTy ℓ Pt}
    {m1 : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ a}
    {m2 : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (a :: Γ) b}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
    {Q1 : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) a).denote → St → Prop}
    {Q2 : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) b).denote → St → Prop}
    {B1 B2 : ℕ},
    OK P m1 Q1 B1 →
    OK (Γ := a :: Γ) (fun ρ s' => (∃ s₀, P (envTl ρ) s₀) ∧ Q1 (envTl ρ) (envHd ρ) s') m2
      (fun ρ y s'' => Q2 (envTl ρ) y s'') B2 →
    OK P (.bind m1 m2) Q2 (B1 + B2)
  ite : ∀ {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ .bool)
    {mT mF : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t}
    {Pe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
    {Qe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Bool → Prop}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → St → Prop}
    {Be Bt Bf : ℕ},
    ExprOK Pe e Qe Be →
    (∀ ρ s, P ρ s → Pe ρ) →
    OK (fun ρ s => P ρ s ∧ Qe ρ true) mT Q Bt →
    OK (fun ρ s => P ρ s ∧ Qe ρ false) mF Q Bf →
    OK P (.ite e mT mF) Q (Be + max Bt Bf)
  caseOpt : ∀ {Γ : List (HybSrcTy ℓ Pt)} {a t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ (.opt a))
    {mN : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t}
    {mS : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (a :: Γ) t}
    {Pe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
    {Qe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      Option (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) a).denote → Prop}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → St → Prop}
    {Be Bn Bs : ℕ},
    ExprOK Pe e Qe Be →
    (∀ ρ s, P ρ s → Pe ρ) →
    OK (fun ρ s => P ρ s ∧ Qe ρ none) mN Q Bn →
    OK (Γ := a :: Γ) (fun ρ s => P (envTl ρ) s ∧ Qe (envTl ρ) (some (envHd ρ))) mS
      (fun ρ y s' => Q (envTl ρ) y s') Bs →
    OK P (.caseOpt e mN mS) Q (Be + max Bn Bs)
  caseSum : ∀ {Γ : List (HybSrcTy ℓ Pt)} {a b t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ (.sum a b))
    {mL : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (a :: Γ) t}
    {mR : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (b :: Γ) t}
    {Pe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
    {Qe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      Sum (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) a).denote
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) b).denote → Prop}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → St → Prop}
    {Be Bl Br : ℕ},
    ExprOK Pe e Qe Be →
    (∀ ρ s, P ρ s → Pe ρ) →
    OK (Γ := a :: Γ) (fun ρ s => P (envTl ρ) s ∧ Qe (envTl ρ) (.inl (envHd ρ))) mL
      (fun ρ y s' => Q (envTl ρ) y s') Bl →
    OK (Γ := b :: Γ) (fun ρ s => P (envTl ρ) s ∧ Qe (envTl ρ) (.inr (envHd ρ))) mR
      (fun ρ y s' => Q (envTl ρ) y s') Br →
    OK P (.caseSum e mL mR) Q (Be + max Bl Br)
  callC : ∀ {Γ : List (HybSrcTy ℓ Pt)} {dom cod : HybSrcTy ℓ Pt}
    (arg : Expr (HybSrcOps ℓ Pt C encT idOf) Γ dom)
    (body : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (dom :: Γ) cod)
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf) I_src [dom] cod),
    body = body0.renameM renId1 → NoLoop body0 →
    ∀ {Pe : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
      {Qa : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → Prop}
      {Pm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → St → Prop}
      {Qm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote →
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → St → Prop}
      {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → St → Prop}
      {Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
        (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → St → Prop}
      {Ba Bm B : ℕ},
    CallBodyOK Pm body0 Qm Bm →
    ExprOK Pe arg Qa Ba →
    (∀ ρ s, P ρ s → Pe ρ) →
    (∀ ρ x s, P ρ s → Qa ρ x → Pm x s) →
    (∀ ρ x y s s', P ρ s → Qa ρ x → Qm x y s' → Q ρ y s') →
    Ba + Bm ≤ B →
    OK P (.bind (.ret arg) body) Q B
  toCallBodyOK : ∀ {dom cod : HybSrcTy ℓ Pt}
    {Pm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → St → Prop}
    {body0 : Comp (HybSrcOps ℓ Pt C encT idOf) I_src [dom] cod}
    {Qm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → St → Prop}
    {Bm : ℕ},
    OK (Γ := [dom]) (fun ρ s => Pm (envHd ρ) s) body0 (fun ρ y s' => Qm (envHd ρ) y s') Bm →
    CallBodyOK Pm body0 Qm Bm

end HybJudgeAbstract

section HybJudgeCore

attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

@[expose] def realHybIface (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp (Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

@[expose] def slotHybIface (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

@[expose] def HybExprOK
    (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop)
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ t)
    (Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → Prop)
    (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) Af Wdf P
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e))) Q B

@[expose] def RealHybOK
    (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → PUnit → Prop)
    (c : Comp (HybSrcOps ℓ Pt C encT idOf) (realHybIface ℓ Pt C encT) Γ t)
    (Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → PUnit → Prop)
    (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => P ρ PUnit.unit)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)))
    (fun ρ y => Q ρ y PUnit.unit) B

@[expose] def RealHybCallOK
    (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    {dom cod : HybSrcTy ℓ Pt}
    (Pm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → PUnit → Prop)
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf) (realHybIface ℓ Pt C encT) [dom] cod)
    (Qm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → PUnit → Prop)
    (Bm : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => Pm (envHd ρ) PUnit.unit)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) body0)))
    (fun ρ y => Qm (envHd ρ) y PUnit.unit) Bm

@[expose] def SlotHybOK
    (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt))))
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop)
    (c : Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ t)
    (Q : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop)
    (B : ℕ) : Prop :=
  ∀ (Δ : List (Ty (atomicSig ℓ Pt)))
    (envMap : ∀ ⦃u⦄, Var (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (_ : ∀ ⦃u⦄ (v : Var (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) u), isWireOnly (envMap v) = true)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (.tbl (saltSlotStAtomTy ℓ Pt)))
    (_ : isWireOnly rExpr = true),
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
      (fun ρ => P (evalEnvMap envMap ρ) (rExpr.eval ρ))
      (liftFsSlotComp (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c))
      (fun ρ vr => Q (evalEnvMap envMap ρ) vr.1 vr.2) B

@[expose] def SlotHybCallOK
    (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt))))
    {dom cod : HybSrcTy ℓ Pt}
    (Pm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop)
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) [dom] cod)
    (Qm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop)
    (Bm : ℕ) : Prop :=
  ∀ (Δ : List (Ty (atomicSig ℓ Pt))),
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl (envTopFst (Δ := Δ)) (.snd (.var .zero))
      (fun ρ => Pm (envHd ρ).1 (envHd ρ).2)
      (liftFsSlotComp (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) body0))
      (fun ρ vr => Qm (envHd ρ).1 vr.1 vr.2) Bm

@[expose] def SlotHybNoLoop {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (c : Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ t) : Prop :=
  noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
    (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)) = true

private theorem liftReE_wire_self {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t)
    (hr : isWireOnly rExpr = true) :
    SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 rExpr)
      (fun ρ y => y = rExpr.eval ρ) 0 := by
  let σ : ∀ ⦃u⦄, Var [t] u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u
    | _, .zero => rExpr
  have hσ : ∀ ⦃u⦄ (v : Var [t] u), isWireOnly (σ v) = true
    | _, .zero => hr
  exact SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) σ hσ
    (SessOK.liftRe_ret_pure (P := fun _ => True) (Q := fun ρ y => y = envHd ρ) (.var .zero) rfl
      (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | _⟩; rfl)
    (fun _ _ => trivial) (fun _ _ _ h => h)

/-- Concrete `HybJudge` theorem for `real` sessions (`prgZeroMacroBundle` + `liftFsCoinComp`). -/
theorem realHybJudge :
    HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (realHybIface ℓ Pt C encT) PUnit
      (HybExprOK (idOf := idOf) Af Wdf)
      (RealHybOK (idOf := idOf) Af Wdf) (RealHybCallOK (idOf := idOf) Af Wdf)
      (fun _ => True) where
  conseq := by
    intro _ _ _ _ _ _ _ _ _ h hP hQ hB
    exact SessOK.conseq h (fun ρ hp => hP ρ PUnit.unit hp)
      (fun ρ y hp hq => hQ ρ y PUnit.unit PUnit.unit hp hq) hB
  ret_expr := by
    intro _ _ _ _ _ _ _ _ he hP hQ
    exact SessOK.conseq he (fun ρ hp => hP ρ PUnit.unit hp)
      (fun ρ y hp hq => hQ ρ y PUnit.unit hp hq) le_rfl
  bind := by
    intro _ _ _ _ _ _ _ _ _ _ h1 h2
    exact SessOK.liftRe_bind h1
      (SessOK.conseq h2 (fun _ h => ⟨⟨PUnit.unit, h.1⟩, h.2⟩) (fun _ _ _ h => h) le_rfl)
  ite := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ he hP hT hF
    exact SessOK.liftRe_ite_any _
      (SessOK.conseq he (fun ρ hp => hP ρ PUnit.unit hp) (fun _ _ _ h => h) le_rfl) hT hF
  caseOpt := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he hP hN hS
    exact SessOK.liftRe_caseOpt_any _
      (SessOK.conseq he (fun ρ hp => hP ρ PUnit.unit hp) (fun _ _ _ h => h) le_rfl) hN hS
  caseSum := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hP hL hR
    exact SessOK.liftRe_caseSum_any _
      (SessOK.conseq he (fun ρ hp => hP ρ PUnit.unit hp) (fun _ _ _ h => h) le_rfl) hL hR
  callC := by
    intro _ _ _ arg body body0 hbody _ _ _ Pm Qm _ _ _ _ _ hm ha hP hPm hQ hB
    exact SessOK.liftCallC_real (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg body body0 hbody
      (Pm := fun x => Pm x PUnit.unit) (Qm := fun x y => Qm x y PUnit.unit) hm
      (SessOK.conseq ha (fun ρ hp => hP ρ PUnit.unit hp) (fun _ _ _ h => h) le_rfl)
      (fun ρ x hp hq => hPm ρ x PUnit.unit hp hq)
      (fun ρ x y hp hq hm' => hQ ρ x y PUnit.unit PUnit.unit hp hq hm') hB
  toCallBodyOK := by intro _ _ _ _ _ _ h; exact h

/-- Concrete `HybJudge` theorem for `slot` sessions (`multiMacroBundle` + `liftFsSlotComp` + wire-only `SubstOK`). -/
theorem slotHybJudge
    (qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))) :
    HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (slotHybIface ℓ Pt C encT) (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote
      (HybExprOK (idOf := idOf) Af Wdf)
      (SlotHybOK (idOf := idOf) Af Wdf qImpl) (SlotHybCallOK (idOf := idOf) Af Wdf qImpl)
      (SlotHybNoLoop (Dh := Dh) (encPt := encPt) (lam := lam) (idOf := idOf)) where
  conseq := by
    intro _ _ _ _ _ _ _ _ _ h hP hQ hB Δ envMap henv rExpr hr
    exact (h Δ envMap henv rExpr hr).conseq
      (fun ρ hp => hP (evalEnvMap envMap ρ) (rExpr.eval ρ) hp)
      (fun ρ vr hp hq => hQ (evalEnvMap envMap ρ) vr.1 (rExpr.eval ρ) vr.2 hp hq) hB
  ret_expr := by
    intro _ _ e _ Qe _ _ _ he hP hQ Δ envMap henv rExpr hr
    refine SubstOK.retE ?_
    rw [compilePureExpr_multi_eq_prgZero]
    exact (SessOK.liftReE_pair
      (Qa := fun ρ x => Qe (evalEnvMap envMap ρ) x) (Qb := fun ρ y => y = rExpr.eval ρ) _ _
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv he
        (fun ρ hp => hP _ _ hp) (fun _ _ _ h => h))
      ((liftReE_wire_self rExpr hr).conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun ρ vr hp hq => by rw [hq.2]; exact hQ _ vr.1 _ hp hq.1) (Nat.add_zero _).le
  bind := by
    intro _ _ _ _ _ _ Q1 _ _ _ h1 h2 Δ envMap henv rExpr hr
    refine SubstOK.bind (fun ρ vr => Q1 (evalEnvMap envMap ρ) vr.1 vr.2) (h1 Δ envMap henv rExpr hr) ?_
    exact (h2 _ (liftEnvFst envMap) (isWireOnly_liftEnvFst henv) (.snd (.var .zero)) rfl).conseq
      (fun ρ' hp => by
        rcases ρ' with _ | ⟨⟨x, s'⟩, ρ⟩
        rw [evalEnvMap_liftEnvFst]
        exact ⟨⟨rExpr.eval ρ, hp.1⟩, hp.2⟩)
      (fun ρ' vr _ hq => by rcases ρ' with _ | ⟨⟨x, s'⟩, ρ⟩; rw [evalEnvMap_liftEnvFst] at hq; exact hq)
      le_rfl
  ite := by
    intro _ _ _ _ _ _ Qe _ _ _ _ _ he hP hT hF Δ envMap henv rExpr hr
    refine SubstOK.iteE (Qb := fun ρ b => Qe (evalEnvMap envMap ρ) b) ?_
      (hT Δ envMap henv rExpr hr) (hF Δ envMap henv rExpr hr)
    rw [compilePureExpr_multi_eq_prgZero]
    exact SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv he
      (fun ρ hp => hP _ _ hp) (fun _ _ _ h => h)
  caseOpt := by
    intro _ _ _ _ _ _ _ Qe _ _ _ _ _ he hP hN hS Δ envMap henv rExpr hr
    refine SubstOK.caseOptE (Qe := fun ρ o => Qe (evalEnvMap envMap ρ) o) ?_
      (hN Δ envMap henv rExpr hr) ?_
    · rw [compilePureExpr_multi_eq_prgZero]
      exact SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv he
        (fun ρ hp => hP _ _ hp) (fun _ _ _ h => h)
    · exact (hS _ (liftEnv1 envMap) (isWireOnly_liftEnv1 henv) (exprWk1 rExpr)
        (isWireOnly_renameM _ rExpr |>.trans hr)).conseq
        (fun ρ' hp => by
          rcases ρ' with _ | ⟨x, ρ⟩
          rw [evalEnvMap_liftEnv1, exprWk1_eval]; exact hp)
        (fun ρ' vr _ hq => by
          rcases ρ' with _ | ⟨x, ρ⟩
          rw [evalEnvMap_liftEnv1] at hq; exact hq) le_rfl
  caseSum := by
    intro _ _ _ _ _ _ _ _ Qe _ _ _ _ _ he hP hL hR Δ envMap henv rExpr hr
    refine SubstOK.caseSumE (Qe := fun ρ s => Qe (evalEnvMap envMap ρ) s) ?_ ?_ ?_
    · rw [compilePureExpr_multi_eq_prgZero]
      exact SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv he
        (fun ρ hp => hP _ _ hp) (fun _ _ _ h => h)
    · exact (hL _ (liftEnv1 envMap) (isWireOnly_liftEnv1 henv) (exprWk1 rExpr)
        (isWireOnly_renameM _ rExpr |>.trans hr)).conseq
        (fun ρ' hp => by
          rcases ρ' with _ | ⟨x, ρ⟩
          rw [evalEnvMap_liftEnv1, exprWk1_eval]; exact hp)
        (fun ρ' vr _ hq => by
          rcases ρ' with _ | ⟨x, ρ⟩
          rw [evalEnvMap_liftEnv1] at hq; exact hq) le_rfl
    · exact (hR _ (liftEnv1 envMap) (isWireOnly_liftEnv1 henv) (exprWk1 rExpr)
        (isWireOnly_renameM _ rExpr |>.trans hr)).conseq
        (fun ρ' hp => by
          rcases ρ' with _ | ⟨x, ρ⟩
          rw [evalEnvMap_liftEnv1, exprWk1_eval]; exact hp)
        (fun ρ' vr _ hq => by
          rcases ρ' with _ | ⟨x, ρ⟩
          rw [evalEnvMap_liftEnv1] at hq; exact hq) le_rfl
  callC := by
    intro _ _ _ arg body body0 hbody hml _ Qa Pm Qm _ _ _ _ _ hm ha hP hPm hQ hB Δ envMap henv rExpr hr
    refine SubstOK.liftCallC_slot (multiMacroBundle (Pt := Pt) C ℓ encT idOf) envMap rExpr
      arg body body0 hbody hml
      (Qa := fun ρ xr => Qa (evalEnvMap envMap ρ) xr.1 ∧ xr.2 = rExpr.eval ρ)
      (Pm := fun xr => Pm xr.1 xr.2) (Qm := fun xr yr => Qm xr.1 yr.1 yr.2) (hm Δ) ?_
      (fun ρ xr hp hq => by rw [hq.2]; exact hPm _ xr.1 _ hp hq.1)
      (fun ρ xr yr hp hq hm' => hQ _ xr.1 yr.1 _ yr.2 hp hq.1 hm') hB
    rw [compilePureExpr_multi_eq_prgZero]
    exact (SessOK.liftReE_pair
      (Qa := fun ρ x => Qa (evalEnvMap envMap ρ) x) (Qb := fun ρ y => y = rExpr.eval ρ) _ _
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv ha
        (fun ρ hp => hP _ _ hp) (fun _ _ _ h => h))
      ((liftReE_wire_self rExpr hr).conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  toCallBodyOK := by
    intro _ _ _ _ _ _ h Δ
    exact (h _ (envTopFst (Δ := Δ)) isWireOnly_envTopFst (.snd (.var .zero)) rfl).conseq
      (fun ρ hp => by rcases ρ with _ | ⟨⟨x, s⟩, ρ'⟩; exact hp)
      (fun ρ vr _ hq => by rcases ρ with _ | ⟨⟨x, s⟩, ρ'⟩; exact hq) le_rfl

/-- Derived `ret_pure` rule on any `HybJudge` (`0` work, `pureBoundE e = some m`). -/
theorem HybJudge.ret_pure {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ t) {m : ℕ}
    (hb : pureBoundE e = some m)
    (hm : Fits w m) {P Q}
    (hQ : ∀ ρ s, P ρ s →
      Q ρ ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ) s) :
    OK P (.ret e) Q 0 :=
  J.ret_expr e
    (SessOK.liftRe_ret_pure (P := fun _ => True)
      (Q := fun ρ y => y = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ)
      _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e hb) hm
      fun _ _ _ => rfl)
    (fun _ _ _ => trivial) (fun ρ _ s hp hy => by rw [hy]; exact hQ ρ s hp)

/-- Derived `ret_noOps` rule on any `HybJudge` (`0` work, `noOpsB e = true`). -/
theorem HybJudge.ret_noOps {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ t)
    (hno : noOpsB e = true)
    {P Q}
    (hfit : ∀ ρ s, P ρ s → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)) ρ)
    (hQ : ∀ ρ s, P ρ s →
      Q ρ ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ) s) :
    OK P (.ret e) Q 0 :=
  J.ret_expr e
    (SessOK.liftRe_ret_noOps (P := fun ρ => ∃ s, P ρ s)
      (Q := fun ρ y => y = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ)
      (noOpsB_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e hno)
      (fun ρ hp hρ => let ⟨s, hs⟩ := hp; hfit ρ s hs hρ) (fun _ _ _ => rfl))
    (fun ρ s hp => ⟨s, hp⟩) (fun ρ _ s hp hy => by rw [hy]; exact hQ ρ s hp)

/-- Derived `ite` rule on any `HybJudge` for a pure (`pureBoundE e = some m`) condition. -/
theorem HybJudge.ite_pure {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ .bool) {m : ℕ}
    (hb : pureBoundE e = some m)
    (hm : Fits w m) {mT mF : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t} {P Q Bt Bf}
    (hT : OK (fun ρ s => P ρ s ∧
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ = true) mT Q Bt)
    (hF : OK (fun ρ s => P ρ s ∧
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ = false) mF Q Bf) :
    OK P (.ite e mT mF) Q (max Bt Bf) :=
  J.conseq
    (J.ite e
      (SessOK.liftRe_ret_pure (P := fun _ => True)
        (Q := fun ρ b => b = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ)
        _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e hb) hm
        fun _ _ _ => rfl)
      (fun _ _ _ => trivial)
      (J.conseq hT (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ _ _ h => h) le_rfl)
      (J.conseq hF (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ _ _ h => h) le_rfl))
    (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.zero_add _).le

/-- Derived `caseOpt` rule on any `HybJudge` for a pure (`pureBoundE e = some m`) scrutinee. -/
theorem HybJudge.caseOpt_pure {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {a t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ (.opt a)) {m : ℕ}
    (hb : pureBoundE e = some m)
    (hm : Fits w m) {mN : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t}
    {mS : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (a :: Γ) t} {P Q Bn Bs}
    (hN : OK (fun ρ s => P ρ s ∧
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ = none) mN Q Bn)
    (hS : OK (Γ := a :: Γ) (fun ρ s => P (envTl ρ) s ∧
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval (envTl ρ) =
        some (envHd ρ)) mS (fun ρ y s' => Q (envTl ρ) y s') Bs) :
    OK P (.caseOpt e mN mS) Q (max Bn Bs) :=
  J.conseq
    (J.caseOpt e
      (SessOK.liftRe_ret_pure (P := fun _ => True)
        (Q := fun ρ o => o = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ)
        _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e hb) hm
        fun _ _ _ => rfl)
      (fun _ _ _ => trivial)
      (J.conseq hN (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ _ _ h => h) le_rfl)
      (J.conseq hS (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ _ _ h => h) le_rfl))
    (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.zero_add _).le

/-- Derived `callC` rule on any `HybJudge` for a pure (`pureBoundE arg = some m`) argument expression. -/
theorem HybJudge.callC_pure {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {dom cod : HybSrcTy ℓ Pt}
    (arg : Expr (HybSrcOps ℓ Pt C encT idOf) Γ dom)
    (body : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (dom :: Γ) cod)
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf) I_src [dom] cod)
    (hbody : body = body0.renameM renId1) (hml : NoLoop body0)
    {m : ℕ}
    (hb : pureBoundE arg = some m)
    (hmF : Fits w m) {Pm Qm P Q Bm}
    (hm : CallBodyOK Pm body0 Qm Bm)
    (hPm : ∀ ρ s, P ρ s →
      Pm ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)).eval ρ) s)
    (hQ : ∀ ρ y s s', P ρ s →
      Qm ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)).eval ρ) y s' →
      Q ρ y s') :
    OK P (.bind (.ret arg) body) Q Bm :=
  J.callC arg body body0 hbody hml hm
    (SessOK.liftRe_ret_pure (P := fun _ => True)
      (Q := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)).eval ρ)
      _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg hb) hmF
      fun _ _ _ => rfl)
    (fun _ _ _ => trivial)
    (fun ρ _ s hp hx => by rw [hx]; exact hPm ρ s hp)
    (fun ρ _ y s s' hp hx hm' => by rw [hx] at hm'; exact hQ ρ y s s' hp hm')
    (Nat.zero_add _).le

/-- Derived `ite` rule on any `HybJudge` for a `noOpsB e = true` boolean condition. -/
theorem HybJudge.ite_noOps {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (e : Expr (HybSrcOps ℓ Pt C encT idOf) Γ .bool)
    (hno : noOpsB e = true)
    {mT mF : Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ t} {P Q Bt Bf}
    (hfit : ∀ ρ s, P ρ s → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)) ρ)
    (hT : OK (fun ρ s => P ρ s ∧
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ = true) mT Q Bt)
    (hF : OK (fun ρ s => P ρ s ∧
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ = false) mF Q Bf) :
    OK P (.ite e mT mF) Q (max Bt Bf) :=
  J.conseq
    (J.ite e
      (SessOK.liftRe_ret_noOps (P := fun ρ => ∃ s, P ρ s)
        (Q := fun ρ b => b = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e)).eval ρ)
        (noOpsB_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e hno)
        (fun ρ hp hρ => let ⟨s, hs⟩ := hp; hfit ρ s hs hρ) (fun _ _ _ => rfl))
      (fun _ s hp => ⟨s, hp⟩)
      (J.conseq hT (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ _ _ h => h) le_rfl)
      (J.conseq hF (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ _ _ h => h) le_rfl))
    (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.zero_add _).le

/-- Derived `callC` rule on any `HybJudge` for a `noOpsB arg = true` argument expression. -/
theorem HybJudge.callC_noOps {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {Γ : List (HybSrcTy ℓ Pt)} {dom cod : HybSrcTy ℓ Pt}
    (arg : Expr (HybSrcOps ℓ Pt C encT idOf) Γ dom)
    (body : Comp (HybSrcOps ℓ Pt C encT idOf) I_src (dom :: Γ) cod)
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf) I_src [dom] cod)
    (hbody : body = body0.renameM renId1) (hml : NoLoop body0)
    (hno : noOpsB arg = true)
    {Pm Qm P Q Bm}
    (hm : CallBodyOK Pm body0 Qm Bm)
    (hfit : ∀ ρ s, P ρ s → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)) ρ)
    (hPm : ∀ ρ s, P ρ s →
      Pm ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)).eval ρ) s)
    (hQ : ∀ ρ y s s', P ρ s →
      Qm ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)).eval ρ) y s' →
      Q ρ y s') :
    OK P (.bind (.ret arg) body) Q Bm :=
  J.callC arg body body0 hbody hml hm
    (SessOK.liftRe_ret_noOps (P := fun ρ => ∃ s, P ρ s)
      (Q := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg)).eval ρ)
      (noOpsB_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) arg hno)
      (fun ρ hp hρ => let ⟨s, hs⟩ := hp; hfit ρ s hs hρ) (fun _ _ _ => rfl))
    (fun _ s hp => ⟨s, hp⟩)
    (fun ρ _ s hp hx => by rw [hx]; exact hPm ρ s hp)
    (fun ρ _ y s s' hp hx hm' => by rw [hx] at hm'; exact hQ ρ y s s' hp hm')
    (Nat.zero_add _).le

/-- Lift any query-free `RealHybCallOK` certificate (`genUpToBody`, `prependNewSkippedBody`, etc.)
directly to a `Δ`-polymorphic `SlotHybCallOK` preserving an arbitrary state predicate `Pextra`. -/
theorem slotHybCallOK_of_real
    (qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt))))
    {dom cod : HybSrcTy ℓ Pt}
    (body0R : Comp (HybSrcOps ℓ Pt C encT idOf) (realHybIface ℓ Pt C encT) [dom] cod)
    (body0S : Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) [dom] cod)
    (heq : compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) body0S =
      castCoinToSlot (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) body0R))
    (hnz : noZeroLoop (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) body0R) = true)
    {Pm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote → Prop}
    {Qm : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) dom).denote →
      (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) cod).denote → Prop}
    {Bm : ℕ}
    (hReal : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => Pm (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) body0R)))
      (fun ρ y => Qm (envHd ρ) y) Bm)
    (Pextra : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop) :
    SlotHybCallOK (idOf := idOf) Af Wdf qImpl
      (fun x s => Pm x ∧ Pextra s) body0S (fun x y s => Qm x y ∧ Pextra s) Bm := fun Δ => by
  rw [heq]
  exact (substOK_of_real_coinComp (qImpl := qImpl) (envTopFst (Δ := Δ)) isWireOnly_envTopFst
    (.snd (.var .zero)) rfl hnz hReal Pextra).conseq
    (fun ρ hp => by rcases ρ with _ | ⟨⟨x, s⟩, ρ'⟩; exact hp)
    (fun ρ vr _ hq => by rcases ρ with _ | ⟨⟨x, s⟩, ρ'⟩; exact hq) le_rfl

end HybJudgeCore

end Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge
