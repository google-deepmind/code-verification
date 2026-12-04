/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.SokS

/-!
# Kernel-Reduced `evalCompDXG` Arm Certificates & `exactX ≤ dynX` Bridge (`PqCanonKiShcrCerts`)

Untrusted proof module (`std3` axioms only). Provides loop-cap erasure, shape lattice certificates,
and `ki_exactX_le_rawDynX` for `#3` (`PQ-KI-RES-shcr`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow natToBits wordsFor)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface PB PTag Ty Var
  bits bundleT drKeyT hdrT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery Primitives QueryBudget Setup SetupFits32
  keyIndSpec primImpl primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame ramWireMin shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename
  finSidToNatExpr liftRen mapComp tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE atomicRNoneE dispatchKeyIndQ emptyRoAvlE finPairToNatE finTripleToNatE
   initPayToNatE keyIndCoreFuels ren2 ren3 ren4 ren5 ren6 roAvlTy roShadowQueryC runAt2 runAt3
   runAt4 runAt5 runAt6 shcrAccMidTy shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg
   shcrInitMidTy shcrInitPrin1KeyLeg shcrKindChDoneC shcrKindFinishC shcrKindStTy shcrLiftLegArmK
   shcrRegKeyLeg shcrResumePreRoC shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK
   shcrRoListAtomicE shcrSetRoRespC shcrTestLeg wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitArmPostKH shcrInitArmPreKH
   shcrInitiatePostRoCH shcrInitiatePreRoCH shcrKindHandlePostCH shcrKindHandlePreCH
   shcrKindResumeCH shcrResumePostRoCH tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (finValExtra_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthExtraTbl pqAuthMFOpB
  pqAuthMFOpB_of_pqMFOpB pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (hkdfDerive96_byte_lens sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename exprWork_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT canonAuthPrimC
  canonAuthPrimR2 castPB mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPTagQueryG
  canonAuthPrimC_eq_X wdX widenAeadDomG widenDmkDomG widenPBEX widenSigDomG widenSpqrRecvDomG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2 shcrKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval
  (BLin BLin.eval BShp BShpOK CompHooks DXRes EnvBShp EnvBShpOK FuelPoly FuelPoly.const
   FuelPoly.eval LoopCapTag OpHook baseOK compLoopCaps evalCompDXG evalExprDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks
  (FuelPoly.lin auMkOpH auMkOpH_ok capShp capShp_ok layFlat sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
  (BShp.le_ok CapsOK CompHooksOK OpHookOK evalCompDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
  (auCkSOut bcapQCk bcapQCk_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (canonAuthPrimC_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (compLoopCaps_canonAuthPrimC)

/-! ## 1. `evalCompDXG` Shape Lattice, Loop-Cap Erasure & Kernel-Reduced Certificates -/

@[expose] def canonX {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Comp pqAtomicOps pqAuthPrimIface Γ t :=
  mapQueryComp
    (canonAuthPTagQueryG wdX tightWidths (fun g e => Comp.query (I := pqAuthPrimIface) g e)) c

@[expose] def eraseLoopsE : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Expr pqAtomicOps Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .sub a b => .sub (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .mulK k a => .mulK k (eraseLoopsE a)
  | _, _, .divK k a => .divK k (eraseLoopsE a)
  | _, _, .modK k a => .modK k (eraseLoopsE a)
  | _, _, .lt a b => .lt (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .eqN a b => .eqN (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .and a b => .and (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .not a => .not (eraseLoopsE a)
  | _, _, .ite c a b => .ite (eraseLoopsE c) (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .pair a b => .pair (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .fst a => .fst (eraseLoopsE a)
  | _, _, .snd a => .snd (eraseLoopsE a)
  | _, _, .inl a => .inl (eraseLoopsE a)
  | _, _, .inr a => .inr (eraseLoopsE a)
  | _, _, .none => .none
  | _, _, .some a => .some (eraseLoopsE a)
  | _, _, .caseOpt e n s => .caseOpt (eraseLoopsE e) (eraseLoopsE n) (eraseLoopsE s)
  | _, _, .caseSum e l r => .caseSum (eraseLoopsE e) (eraseLoopsE l) (eraseLoopsE r)
  | _, _, .letE x b => .letE (eraseLoopsE x) (eraseLoopsE b)
  | _, _, .op o a => .op o (eraseLoopsE a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (eraseLoopsE x) (eraseLoopsE l)
  | _, _, .len l => .len (eraseLoopsE l)
  | _, _, .take n l => .take (eraseLoopsE n) (eraseLoopsE l)
  | _, _, .appendL _ a b => .appendL 0 (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .findB _ l p => .findB 0 (eraseLoopsE l) (eraseLoopsE p)
  | _, _, .anyB _ l p => .anyB 0 (eraseLoopsE l) (eraseLoopsE p)
  | _, _, .mapB _ l f => .mapB 0 (eraseLoopsE l) (eraseLoopsE f)
  | _, _, .foldrB _ l z f => .foldrB 0 (eraseLoopsE l) (eraseLoopsE z) (eraseLoopsE f)
  | _, _, .tconst a => .tconst (eraseLoopsE a)
  | _, _, .tget m i => .tget (eraseLoopsE m) (eraseLoopsE i)
  | _, _, .tset m i a => .tset (eraseLoopsE m) (eraseLoopsE i) (eraseLoopsE a)

@[expose] def eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps I Γ t → Comp pqAtomicOps I Γ t
  | _, _, .ret e => .ret (eraseLoopsE e)
  | _, _, .bind c k => .bind (eraseLoopsC c) (eraseLoopsC k)
  | _, _, .ite b c d => .ite (eraseLoopsE b) (eraseLoopsC c) (eraseLoopsC d)
  | _, _, .caseOpt e n s => .caseOpt (eraseLoopsE e) (eraseLoopsC n) (eraseLoopsC s)
  | _, _, .caseSum e l r => .caseSum (eraseLoopsE e) (eraseLoopsC l) (eraseLoopsC r)
  | _, _, .sample s e => .sample s (eraseLoopsE e)
  | _, _, .query g e => .query g (eraseLoopsE e)
  | _, _, .iter _ e body => .iter 0 (eraseLoopsE e) (eraseLoopsC body)
  | _, _, .findM _ l p => .findM 0 (eraseLoopsE l) (eraseLoopsC p)
  | _, _, .anyM _ l p => .anyM 0 (eraseLoopsE l) (eraseLoopsC p)
  | _, _, .mapM _ l f => .mapM 0 (eraseLoopsE l) (eraseLoopsC f)
  | _, _, .consumeFirstM _ l p mk => .consumeFirstM 0 (eraseLoopsE l) (eraseLoopsC p) (eraseLoopsE mk)
  | _, _, .foldM _ l z f => .foldM 0 (eraseLoopsE l) (eraseLoopsE z) (eraseLoopsC f)

theorem eraseLoopsE_exprRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (e : Expr pqAtomicOps Δ₁ t) :
    eraseLoopsE (exprRename ξ e) = exprRename ξ (eraseLoopsE e) := by
  induction e generalizing Δ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih =>
    simp only [exprRename, eraseLoopsE, ih]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2
  | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2
  | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    simp only [exprRename, eraseLoopsE, ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [exprRename, eraseLoopsE, ih1, ih2, ih3]

theorem eraseLoopsC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps I Δ₁ t) :
    eraseLoopsC (compRename ξ c) = compRename ξ (eraseLoopsC c) := by
  induction c generalizing Δ₂ with
  | ret _ | sample _ _ | query _ _ => simp only [compRename, eraseLoopsC, eraseLoopsE_exprRename]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compRename, eraseLoopsC, eraseLoopsE_exprRename, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compRename, eraseLoopsC, eraseLoopsE_exprRename, ih]

theorem eraseLoopsC_pqPrimToAuthC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) :
    eraseLoopsC (pqPrimToAuthC c) = pqPrimToAuthC (eraseLoopsC c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [pqPrimToAuthC, eraseLoopsC, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [pqPrimToAuthC, eraseLoopsC, ih]

theorem eraseLoopsE_castPB {a b : ℕ+} (h : a = b) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT a)) :
    eraseLoopsE (castPB h e) = castPB h (eraseLoopsE e) := by
  cases h; rfl

theorem eraseLoopsE_widenPBEX (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    eraseLoopsE (widenPBEX k M e) = widenPBEX k M (eraseLoopsE e) := by
  unfold widenPBEX
  split_ifs with h hlt
  · exact eraseLoopsE_castPB h e
  · simp only [eraseLoopsE_castPB, eraseLoopsE]
  · rfl

theorem eraseLoopsE_widenSpqrRecvDomG (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    eraseLoopsE (widenSpqrRecvDomG wdX c M e) = widenSpqrRecvDomG wdX c M (eraseLoopsE e) := by
  unfold widenSpqrRecvDomG wdX
  split_ifs with h
  · subst h; rfl
  · simp only [eraseLoopsE, eraseLoopsE_widenPBEX]

theorem eraseLoopsE_widenDmkDomG (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    eraseLoopsE (widenDmkDomG wdX s M e) = widenDmkDomG wdX s M (eraseLoopsE e) := by
  unfold widenDmkDomG wdX
  split_ifs with h
  · subst h; rfl
  · simp only [eraseLoopsE, eraseLoopsE_widenPBEX]

theorem eraseLoopsE_widenAeadDomG (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    eraseLoopsE (widenAeadDomG wdX a b A B e) = widenAeadDomG wdX a b A B (eraseLoopsE e) := by
  unfold widenAeadDomG wdX
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [eraseLoopsE, eraseLoopsE_widenPBEX]

theorem eraseLoopsC_canonQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : AuthPTag) (e : Expr pqAtomicOps Γ g.dom) :
    eraseLoopsC (canonAuthPTagQueryG wdX W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      g e) =
    canonAuthPTagQueryG wdX W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      g (eraseLoopsE e) := by
  rcases g with t | t
  · cases t <;>
      dsimp only [AuthPTag.dom, PTag.dom] at e <;>
      dsimp only [canonAuthPTagQueryG, widenSigDomG, wdX] <;>
      try split_ifs with h
    all_goals try (subst h; rfl)
    all_goals simp [eraseLoopsC, eraseLoopsE, eraseLoopsE_widenPBEX]
  · cases t <;>
      dsimp only [AuthPTag.dom, _root_.SignalPqxdh.Costed.FirstMsgPTag.dom] at e <;>
      dsimp only [canonAuthPTagQueryG, wdX] <;>
      try split_ifs with h
    all_goals try (rcases h with ⟨rfl, rfl⟩; rfl)
    all_goals try subst h
    all_goals simp [eraseLoopsC, eraseLoopsE, eraseLoopsE_widenPBEX,
      eraseLoopsE_widenSpqrRecvDomG, eraseLoopsE_widenDmkDomG, eraseLoopsE_widenAeadDomG]

theorem eraseLoopsC_canonX {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    eraseLoopsC (canonX c) = canonX (eraseLoopsC c) := by
  unfold canonX
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e => exact eraseLoopsC_canonQuery tightWidths g e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [mapQueryComp, eraseLoopsC, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [mapQueryComp, eraseLoopsC, ih]

theorem evalExprDXG_eraseLoopsE (H : OpHook) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ t),
      evalExprDXG H cs sh (eraseLoopsE e) = evalExprDXG H cs sh e := by
  intro Γ t cs sh e
  induction e generalizing cs with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih =>
    simp only [eraseLoopsE, evalExprDXG, ih]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2
  | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2
  | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    simp only [eraseLoopsE, evalExprDXG, ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [eraseLoopsE, evalExprDXG, ih1, ih2, ih3]

theorem evalCompDXG_eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (H : OpHook) (CH : CompHooks I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (c : Comp pqAtomicOps I Γ t),
      evalCompDXG H CH cs sh (eraseLoopsC c) = evalCompDXG H CH cs sh c := by
  intro Γ t cs sh c
  induction c generalizing cs with
  | ret e => exact evalExprDXG_eraseLoopsE H cs sh e
  | sample _ e | query _ e => simp only [eraseLoopsC, evalCompDXG, evalExprDXG_eraseLoopsE]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [eraseLoopsC, evalCompDXG, evalExprDXG_eraseLoopsE, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [eraseLoopsC, evalCompDXG, evalExprDXG_eraseLoopsE, ih]

@[expose] def bytesBot (b : BLin) : (t : Ty pqAtomicSig) → BShp t
  | .base (.pbytes _) | .base (.bytes _) => b
  | .base _ => ⟨0, 0⟩
  | .nat => none
  | .prod t u | .sum t u => (bytesBot b t, bytesBot b u)
  | .opt t | .list t | .tbl t => bytesBot b t
  | .unit | .bool => ()

@[expose] def kiRawAns : AnsPred pqAuthPrimIface :=
  pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap

@[expose] def kiRawBitsQ (w : ℕ) (g : pqAuthPrimIface.Tag)
    (x : (pqAuthPrimIface.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + 68 * keyIndAnsCap + w + 14306

@[expose] def kiRawTightSiteD (w : ℕ) : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, kiRawBitsQ w⟩

@[expose] def kiQFuel (a : BLin) : FuelPoly :=
  FuelPoly.lin (49 * a.c + 68 * keyIndAnsCap + 192 + 14306) (49 * a.kq)

@[expose] def kiQOut (g : pqAuthPrimIface.Tag) (sh : BShp (pqAuthPrimIface.dom g)) :
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g)) :=
  if layFlat (pqAuthPrimAnsBridge.codLay g) then
    (bcapQCk g sh).map fun a => (kiQFuel a, capShp (keyIndAnsCap / 9) _)
  else none

@[expose] def kiRawCH : CompHooks pqAuthPrimIface := ⟨auCkSOut, kiQOut⟩

theorem kiRawCH_ok (F : AuthKindFuels) (M L : ℕ) {w : ℕ} (hw0 : 0 < w) (hw2 : w ≤ 192) :
    CompHooksOK F M L kiRawAns (kiRawTightSiteD w) kiRawCH := by
  refine ⟨fun s sh r hr x _ => ?_, fun g sh r hr x hx => ?_⟩
  · cases s with
    | bool =>
      simp only [kiRawCH, auCkSOut, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [kiRawTightSiteD, FuelPoly.eval, FuelPoly.const], fun _ _ => trivial⟩
    | index N =>
      simp only [kiRawCH, auCkSOut, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [kiRawTightSiteD, FuelPoly.eval, FuelPoly.const], fun y hy => by
        have := sampleIndex_le N y hy
        show y ≤ N + 0 * L; simpa using this⟩
    | base b =>
      simp only [kiRawCH, auCkSOut, Option.some.injEq] at hr; subst hr
      refine ⟨by simp [kiRawTightSiteD, FuelPoly.eval, FuelPoly.const], fun y _ => ?_⟩
      cases b <;> trivial
  · simp only [kiRawCH, kiQOut] at hr
    split at hr
    · rename_i hf
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine ⟨?_, fun y hy => capShp_ok L _ _ y hf hy⟩
      have hE := bcapQCk_ok hw0 L g sh a x ha hx
      show kiRawBitsQ w g x ≤ (kiQFuel a).eval F M L
      unfold kiRawBitsQ
      generalize (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length = E at hE ⊢
      have e2 : 49 * a.kq * L = 49 * (a.kq * L) := Nat.mul_assoc _ _ _
      simp only [kiQFuel, FuelPoly.eval, FuelPoly.lin, BLin.eval] at hE ⊢
      rw [e2]
      omega
    · simp at hr

@[expose] def kiRawHonestAns : AnsPred pqAuthPrimIface
  | .inl .x25519, _, y => y.length = 32
  | .inl .x25519Base, _, y => y.length = 32
  | .inl .pow8, _, y => y.length = 32
  | .inl .sigPkGen, _, y => y.length = 32
  | .inl (.sigSign _), _, y => y.length = 64
  | .inl .isCanonical, _, _ => True
  | .inl (.sigVerify _), _, _ => True
  | .inl .kemKeyGen, _, y => y.1.length = 1568 ∧ y.2.length = 3168
  | .inl .kemEncaps, _, y => ∀ p, y = some p → p.1.length = 32 ∧ p.2.length = 1568
  | .inl .kemDecaps, _, y => ∀ p, y = some p → p.length = 32
  | .inl (.hkdfDerive96 _), _, y => y.1.length = 32 ∧ y.2.1.length = 32 ∧ y.2.2.length = 32
  | .inr _, _, _ => False

@[expose] def kiHonestSiteD : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF 64).opX, fun _ _ => 6, fun _ _ => 0⟩

@[expose] def kiHonestQOut : (g : pqAuthPrimIface.Tag) → BShp (pqAuthPrimIface.dom g) →
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g))
  | .inl .kemKeyGen, _ => some (.zero, (⟨1568, 0⟩, ⟨3168, 0⟩))
  | .inl .kemEncaps, _ => some (.zero, (⟨32, 0⟩, ⟨1568, 0⟩))
  | .inl _, _ => some (.zero, capShp 64 _)
  | .inr _, _ => none

@[expose] def kiHonestCH : CompHooks pqAuthPrimIface := ⟨auCkSOut, kiHonestQOut⟩

theorem kiHonestCH_ok (F : AuthKindFuels) (M L : ℕ) :
    CompHooksOK F M L kiRawHonestAns kiHonestSiteD kiHonestCH := by
  refine ⟨fun s sh r hr x _ => ?_, fun g sh r hr x _ => ?_⟩
  · cases s with
    | bool =>
      simp only [kiHonestCH, auCkSOut, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun _ _ => trivial⟩
    | index N =>
      simp only [kiHonestCH, auCkSOut, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun y hy => by
        have := sampleIndex_le N y hy
        show y ≤ N + 0 * L; simpa using this⟩
    | base b =>
      simp only [kiHonestCH, auCkSOut, Option.some.injEq] at hr; subst hr
      refine ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun y _ => ?_⟩
      cases b <;> trivial
  · rcases g with pt | ft
    · cases pt with
      | x25519 | x25519Base | pow8 | sigPkGen =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy
        show y.length ≤ 64 + 0 * L; omega
      | sigSign _ =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy
        show y.length ≤ 64 + 0 * L; omega
      | isCanonical | sigVerify _ =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        exact ⟨Nat.zero_le _, fun _ _ => trivial⟩
      | kemKeyGen =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy
        exact ⟨by show y.1.length ≤ 1568 + 0 * L; omega,
          by show y.2.length ≤ 3168 + 0 * L; omega⟩
      | kemEncaps =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy p hp => ?_⟩
        obtain ⟨h1, h2⟩ := hy p hp
        exact ⟨by show p.1.length ≤ 32 + 0 * L; omega,
          by show p.2.length ≤ 1568 + 0 * L; omega⟩
      | kemDecaps =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy p hp => ?_⟩
        have h1 := hy p hp
        show p.length ≤ 64 + 0 * L; omega
      | hkdfDerive96 _ =>
        simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy
        exact ⟨by show y.1.length ≤ 64 + 0 * L; omega,
          by show y.2.1.length ≤ 64 + 0 * L; omega,
          by show y.2.2.length ≤ 64 + 0 * L; omega⟩
    · simp [kiHonestCH, kiHonestQOut] at hr

@[expose] def respBShp (B B1568 : ℕ) : (t : Ty pqAtomicSig) → BShp t
  | .base (.pbytes m) | .base (.bytes m) =>
    if m.val = 1568 then ⟨B1568, 0⟩ else ⟨B, 0⟩
  | .base _ => ⟨0, 0⟩
  | .nat => none
  | .prod t u | .sum t u => (respBShp B B1568 t, respBShp B B1568 u)
  | .opt t | .list t | .tbl t => respBShp B B1568 t
  | .unit | .bool => ()

@[expose] def kiShcrStShp (B B1568 B3168 : ℕ) : BShp shcrKindStTy :=
  let c0 : BLin := ⟨0, 0⟩
  let cB : BLin := ⟨B, 0⟩
  let c1568 : BLin := ⟨B1568, 0⟩
  let c3168 : BLin := ⟨B3168, 0⟩
  let cSecQ : BLin := ⟨32 + 5 * B, 1⟩
  let cQ : BLin := ⟨0, 1⟩
  let cChosen : BLin := ⟨1568, 1⟩
  let dkShp : BShp (drKeyT (ℓ := 0) (Pt := Empty)) := bytesBot cB _
  let sidShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sessionIdTy) :=
    bytesBot c0 _
  let hdrInitShp : BShp (hdrT (ℓ := 0) (Pt := Empty)) :=
    (cB, (cB, (c0, (c0, (c0, c1568)))))
  let hdrRespShp : BShp (hdrT (ℓ := 0) (Pt := Empty)) := bytesBot cQ _
  let prinShp :
      BShp (embedTy (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy)) :=
    bytesBot cB _
  let spkShp : BShp (embedTy (.prod (.prod .nat .nat)
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy)) :=
    ((none, none), (cB, (cB, (cB, (c3168, (c1568, (cB, ())))))))
  let opkShp : BShp (embedTy (.prod (.prod .nat (.prod .nat .nat))
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.opkEntryTy)) :=
    bytesBot cB _
  let sessShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy) :=
    (sidShp, (none, (cB, (cB, (cB, (cQ, ((), ((), ((), (cB, ((),
      (dkShp, (dkShp, (hdrInitShp, ((), ())))))))))))))))
  let respShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy) :=
    (sidShp, (cB, (cB, (cB, (c1568, (hdrRespShp, ((), (dkShp, (dkShp, ((), ()))))))))))
  let baseShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy) :=
    ((), (prinShp, (spkShp, (opkShp, (sessShp, (respShp,
      (bytesBot c0 _, (bytesBot c0 _, (bytesBot cQ _,
        ((cSecQ, dkShp), (⟨B, 1⟩, ⟨B, 1⟩)))))))))))
  let initRecShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initRecTy) :=
    (none, (sidShp, (cQ, (c1568, cB))))
  let recvRecShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.recvRecTy) :=
    (none, (none, (none, (c1568, (c3168, (cQ, cB))))))
  let shcrShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy) :=
    (baseShp, ((none, none), (⟨1568, 0⟩, (⟨3168, 0⟩, (none,
      (initRecShp, (recvRecShp, (none, cChosen))))))))
  let avlShp : BShp roAvlTy :=
    (none, (none, ((cSecQ, dkShp), (none, (none, none)))))
  (shcrShp, avlShp)

@[expose] def stShpRaw : BShp shcrKindStTy := kiShcrStShp 14563 14563 14563
@[expose] def stShpHon : BShp shcrKindStTy := kiShcrStShp 64 1568 3168
@[expose] def rShpRaw (t : Ty pqAtomicSig) : BShp t := respBShp 14563 14563 t
@[expose] def rShpHon (t : Ty pqAtomicSig) : BShp t := respBShp 64 1568 t

@[expose] def kiPauseShp (B : ℕ) :
    BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) :=
  (bytesBot ⟨0, 0⟩ _, (bytesBot ⟨0, 1⟩ _, bytesBot ⟨B, 0⟩ _))

@[expose] def polyLe (a b : FuelPoly) : Bool :=
  decide (a.c ≤ b.c) && decide (a.kOn ≤ b.kOn) && decide (a.kOn2 ≤ b.kOn2) &&
  decide (a.kDh ≤ b.kDh) && decide (a.kDh2 ≤ b.kDh2) && decide (a.kRo ≤ b.kRo) &&
  decide (a.kH ≤ b.kH) && decide (a.kL ≤ b.kL) && decide (a.kHL ≤ b.kHL) &&
  decide (a.kOnL ≤ b.kOnL) && decide (a.kDhL ≤ b.kDhL)

theorem polyLe_eval {a b : FuelPoly} (h : polyLe a b = true)
    (F : AuthKindFuels) (M L : ℕ) : a.eval F M L ≤ b.eval F M L := by
  simp only [polyLe, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  simp only [FuelPoly.eval]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add
                (Nat.add_le_add
                  (Nat.add_le_add
                    (Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2))
                    (Nat.mul_le_mul_right _ h3))
                  (Nat.mul_le_mul_right _ h4))
                (Nat.mul_le_mul_right _ h5))
              (Nat.mul_le_mul_right _ h6))
            (Nat.mul_le_mul_right _ h7))
          (Nat.mul_le_mul_right _ h8))
        (Nat.mul_le_mul_right _ h9))
      (Nat.mul_le_mul_right _ h10))
    (Nat.mul_le_mul_right _ h11)

@[expose] def certPairOK {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp Γ) (out1 out2 : BShp t) (fp : FuelPoly)
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Bool :=
  match evalCompDXG auMkOpH kiRawCH cs sh1 c, evalCompDXG auMkOpH kiHonestCH cs sh2 c with
  | some (p1, s1, []), some (_, s2, []) =>
    polyLe p1 fp && BShp.le t s1 out1 && BShp.le t s2 out2
  | _, _ => false

theorem certPairOK_congr_erase {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp Γ) (out1 out2 : BShp t) (fp : FuelPoly)
    (c c₀ : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (he : eraseLoopsC c = eraseLoopsC c₀) :
    certPairOK cs sh1 sh2 out1 out2 fp c = certPairOK cs sh1 sh2 out1 out2 fp c₀ := by
  unfold certPairOK
  rw [← evalCompDXG_eraseLoopsC auMkOpH kiRawCH cs sh1 c,
      ← evalCompDXG_eraseLoopsC auMkOpH kiHonestCH cs sh2 c, he,
      evalCompDXG_eraseLoopsC auMkOpH kiRawCH cs sh1 c₀,
      evalCompDXG_eraseLoopsC auMkOpH kiHonestCH cs sh2 c₀]

theorem certPairOK_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (F : AuthKindFuels) (M L1 L2 : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {cs : List LoopCapTag} {sh1 sh2 : EnvBShp Γ} {out1 out2 : BShp t} {fp : FuelPoly}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hc : certPairOK cs sh1 sh2 out1 out2 fp c = true)
    (hk : CapsOK F M (compLoopCaps c ++ []) cs) (ρ : Env Γ) :
    (EnvBShpOK L1 sh1 ρ →
      dynX kiRawAns (kiRawTightSiteD w) c ρ ≤ fp.eval F M L1 ∧
      ∀ y ∈ gsupp pqAuthPrimIface kiRawAns (wireEval c ρ), BShpOK L1 t out1 y) ∧
    (EnvBShpOK L2 sh2 ρ →
      ∀ y ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ), BShpOK L2 t out2 y) := by
  unfold certPairOK at hc
  split at hc
  · rename_i p1 s1 p2 s2 hev1 hev2
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨hple, hle1⟩, hle2⟩
    refine ⟨fun hρ1 => ?_, fun hρ2 y hy => ?_⟩
    · have hs1 := (evalCompDXG_sound F M L1 kiRawAns (kiRawTightSiteD w)
        auMkOpH (auMkOpH_ok F M L1 hw64) kiRawCH (kiRawCH_ok F M L1 (by omega) hw192)
        c cs sh1 (p1, s1, []) hev1 [] hk).2 ρ hρ1
      exact ⟨hs1.1.trans (polyLe_eval hple F M L1),
        fun y hy => BShp.le_ok L1 t s1 out1 y hle1 (hs1.2 y hy)⟩
    · have hs2 := (evalCompDXG_sound F M L2 kiRawHonestAns kiHonestSiteD
        auMkOpH (auMkOpH_ok F M L2 (by decide)) kiHonestCH (kiHonestCH_ok F M L2)
        c cs sh2 (p2, s2, []) hev2 [] hk).2 ρ hρ2
      exact BShp.le_ok L2 t s2 out2 y hle2 (hs2.2 y hy)
  · simp at hc

/-! ### `S`-independent generic arm bodies & `decide +kernel` Certificates -/

@[expose] def kiS0 : Setup := ⟨0, 0, 0, 0, 0, 0⟩

abbrev kiRTy : Ty pqAtomicSig :=
  embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy

@[expose] def roArm2G (K : ℕ) :
    Comp pqAtomicOps pqPrimIface [PB 192, shcrKindStTy] (.prod kiRTy shcrKindStTy) :=
  .bind (roShadowQueryC tlPrimKeyInd K (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0)
    (.bind (runAt3 (.fst .v0) (.fst (.snd .v0)) (.fst .v2) (mapComp tlPrimKeyInd shcrSetRoRespC))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))

@[expose] def initArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqPrimIface
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy]
      (.prod kiRTy shcrKindStTy) :=
  .bind (runAt2 (.fst .v1) .v0 (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S M opk)))
    (.caseSum .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
      (.bind (roShadowQueryC tlPrimKeyInd K
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4)
          (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S M)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))

@[expose] def initArmPre2G (S : Setup) (M K : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqPrimIface
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy]
      (.sum (.prod kiRTy shcrKindStTy)
            (.prod (PB 1568)
              (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)
                     shcrKindStTy))) :=
  .bind (runAt2 (.fst .v1) .v0 (mapComp tlPrimKeyInd (tryPauseHC S M opk
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
             _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)))
    (.caseOpt .v0
      (.bind (compRename (fun {t} (v : Var [_, _] t) => .succ v) (initArmPost2G S M K opk))
        (.ret (.inl .v0)))
      (.ret (.inr (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v0)))))))))
        (.pair .v0 .v3)))))

@[expose] def accArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqPrimIface
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy, shcrKindStTy]
      (.prod kiRTy shcrKindStTy) :=
  .bind (runAt2 (.fst .v1) .v0 (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S M opk)))
    (.caseOpt .v0
      (.ret (.pair (@atomicRNoneE kiS0 _) .v2))
      (.bind (roShadowQueryC tlPrimKeyInd K
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) .v3
          (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S M opk)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))

@[expose] def resume2G (S : Setup) (M K : ℕ) :
    Comp pqAtomicOps pqPrimIface
      [shcrKindStTy,
       embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
       .prod (PB 32) (PB 1568)]
      (.prod kiRTy shcrKindStTy) :=
  shcrKindResumeCH S M K

@[expose] def polyOn : FuelPoly :=
  { FuelPoly.zero with c := 255000000, kOn := 271000000, kH := 4600000, kL := 12000, kOnL := 450 }

@[expose] def polyRo : FuelPoly :=
  { FuelPoly.zero with c := 4610, kH := 86, kL := 3, kHL := 63 }

@[expose] def polyResume : FuelPoly :=
  { FuelPoly.zero with c := 86000000, kOn := 148000000, kH := 3700000, kL := 3100, kOnL := 441 }

@[expose] def legCertOK {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (cs : List LoopCapTag)
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS) : Bool :=
  certPairOK cs
    (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil))
    (.cons stShpHon.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil))
    (rShpRaw _, stShpRaw.1) (rShpHon _, stShpHon.1) polyOn
    (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd leg)))

theorem legCertOK_congr {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (cs : List LoopCapTag)
    (leg leg₀ : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (he : eraseLoopsC (mapComp tlPrimKeyInd leg) = eraseLoopsC (mapComp tlPrimKeyInd leg₀)) :
    legCertOK cs leg = legCertOK cs leg₀ := by
  unfold legCertOK
  refine certPairOK_congr_erase _ _ _ _ _ _ _ _ ?_
  rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, he,
      ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX]

theorem cert_initPrin (M : ℕ) :
    legCertOK [.kOn] (shcrInitPrin1KeyLeg M) = true := by
  rw [legCertOK_congr [.kOn] (shcrInitPrin1KeyLeg M) (shcrInitPrin1KeyLeg 0) rfl]
  decide +kernel

theorem cert_corrupt (M : ℕ) :
    legCertOK [.kOn, .kOn] (shcrCorruptLeg M) = true := by
  rw [legCertOK_congr [.kOn, .kOn] (shcrCorruptLeg M) (shcrCorruptLeg 0) rfl]
  decide +kernel

theorem cert_genSpk (S : Setup) (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrActiveGenSpkLeg S M) = true := by
  rw [legCertOK_congr _ (shcrActiveGenSpkLeg S M) (shcrActiveGenSpkLeg kiS0 0) rfl]
  decide +kernel

theorem cert_genOpk (M : ℕ) :
    legCertOK [.kOn] (shcrGenOpkLeg M) = true := by
  rw [legCertOK_congr [.kOn] (shcrGenOpkLeg M) (shcrGenOpkLeg 0) rfl]
  decide +kernel

theorem cert_test (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrTestLeg M) = true := by
  rw [legCertOK_congr _ (shcrTestLeg M) (shcrTestLeg 0) rfl]
  decide +kernel

theorem cert_revDh (M : ℕ) :
    legCertOK [] (shcrRevDhLeg M) = true := by
  rw [legCertOK_congr [] (shcrRevDhLeg M) (shcrRevDhLeg 0) rfl]
  decide +kernel

theorem cert_revSess (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn] (shcrRevSessLeg M) = true := by
  rw [legCertOK_congr _ (shcrRevSessLeg M) (shcrRevSessLeg 0) rfl]
  decide +kernel

theorem cert_regKey : legCertOK [] shcrRegKeyLeg = true := by
  decide +kernel

theorem cert_revSpk (M : ℕ) :
    legCertOK [.kOn, .kOn] (shcrRevSpkLeg M) = true := by
  rw [legCertOK_congr _ (shcrRevSpkLeg M) (shcrRevSpkLeg 0) rfl]
  decide +kernel

theorem erase_roShadow {Γ : List (Ty pqAtomicSig)} (K : ℕ)
    (roL : Expr pqAtomicOps Γ _) (tbl : Expr pqAtomicOps Γ _) (sec : Expr pqAtomicOps Γ _) :
    eraseLoopsC (roShadowQueryC tlPrimKeyInd K roL tbl sec) =
      eraseLoopsC (roShadowQueryC tlPrimKeyInd 0 roL tbl sec) := rfl

theorem erase_roArm2G (K : ℕ) :
    eraseLoopsC (roArm2G K) = eraseLoopsC (roArm2G 0) := by
  unfold roArm2G
  simp only [eraseLoopsC, erase_roShadow K]

theorem cert_roArm2 (K : ℕ) :
    certPairOK [.hCap, .hCap]
      (.cons (⟨0, 1⟩ : BLin) (.cons stShpRaw .nil))
      (.cons (⟨0, 1⟩ : BLin) (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyRo
      (canonX (pqPrimToAuthC (roArm2G K))) = true := by
  rw [certPairOK_congr_erase _ _ _ _ _ _ _ (canonX (pqPrimToAuthC (roArm2G 0)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_roArm2G,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  decide +kernel

theorem erase_initArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    eraseLoopsC (initArmPost2G S M K opk) = eraseLoopsC (initArmPost2G kiS0 0 0 opk) := by
  have h1 : eraseLoopsC (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S M opk)) =
      eraseLoopsC (mapComp tlPrimKeyInd (shcrInitiatePreRoCH kiS0 0 opk)) := by
    cases opk <;> rfl
  have h2 : eraseLoopsC (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S M)) =
      eraseLoopsC (mapComp tlPrimKeyInd (shcrInitiatePostRoCH kiS0 0)) := rfl
  unfold initArmPost2G runAt2 runAt4
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_roShadow K, h1, h2]

theorem erase_initArmPre2G (S : Setup) (M K : ℕ) (opk : Bool) :
    eraseLoopsC (initArmPre2G S M K opk) = eraseLoopsC (initArmPre2G kiS0 0 0 opk) := by
  have h0 : eraseLoopsC (mapComp tlPrimKeyInd (tryPauseHC S M opk
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
             _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)) =
    eraseLoopsC (mapComp tlPrimKeyInd (tryPauseHC kiS0 0 opk
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
             _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)) := by
    cases opk <;> rfl
  unfold initArmPre2G runAt2
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_initArmPost2G S M K opk, h0]

theorem erase_accArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    eraseLoopsC (accArmPost2G S M K opk) = eraseLoopsC (accArmPost2G kiS0 0 0 opk) := by
  have h1 : eraseLoopsC (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S M opk)) =
      eraseLoopsC (mapComp tlPrimKeyInd (shcrAcceptPreRoCH kiS0 0 opk)) := by
    cases opk <;> rfl
  have h2 : eraseLoopsC (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S M opk)) =
      eraseLoopsC (mapComp tlPrimKeyInd (shcrAcceptPostRoCH kiS0 0 opk)) := by
    cases opk <;> rfl
  unfold accArmPost2G runAt2 runAt5
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_roShadow K, h1, h2]

theorem erase_resume2G (S : Setup) (M K : ℕ) :
    eraseLoopsC (resume2G S M K) = eraseLoopsC (resume2G kiS0 0 0) := by
  have h2 : eraseLoopsC (mapComp tlPrimKeyInd (shcrResumePostRoCH S M)) =
      eraseLoopsC (mapComp tlPrimKeyInd (shcrResumePostRoCH kiS0 0)) := rfl
  unfold resume2G shcrKindResumeCH runAt3 runAt6
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_roShadow K, h2]

@[expose] def csInitPost : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .hCap, .hCap, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn]

theorem cert_initPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK csInitPost
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy))
        (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy))
        (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyOn
      (canonX (pqPrimToAuthC (initArmPost2G S M K opk))) = true := by
  rw [certPairOK_congr_erase _ _ _ _ _ _ _ (canonX (pqPrimToAuthC (initArmPost2G kiS0 0 0 opk)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_initArmPost2G S M K opk,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  cases opk <;> decide +kernel

@[expose] def csInitPre : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .hCap, .hCap, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn]

theorem cert_initPre (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK csInitPre
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy))
        (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy))
        (.cons stShpHon .nil))
      ((rShpRaw _, stShpRaw), (⟨1568, 1⟩, (kiPauseShp 14563, stShpRaw)))
      ((rShpHon _, stShpHon), (⟨1568, 1⟩, (kiPauseShp 64, stShpHon))) polyOn
      (canonX (pqPrimToAuthC (initArmPre2G S M K opk))) = true := by
  rw [certPairOK_congr_erase _ _ _ _ _ _ _ (canonX (pqPrimToAuthC (initArmPre2G kiS0 0 0 opk)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_initArmPre2G S M K opk,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  cases opk <;> decide +kernel

@[expose] def csAccPost (opk : Bool) : List LoopCapTag :=
  if opk then
    [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .hCap, .hCap, .kOn, .kOn, .kOn, .kOn]
  else
    [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .hCap, .hCap, .kOn, .kOn, .kOn, .kOn]

theorem cert_accPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK (csAccPost opk)
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy))
        (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy))
        (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyOn
      (canonX (pqPrimToAuthC (accArmPost2G S M K opk))) = true := by
  rw [certPairOK_congr_erase _ _ _ _ _ _ _ (canonX (pqPrimToAuthC (accArmPost2G kiS0 0 0 opk)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_accArmPost2G S M K opk,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  cases opk <;> decide +kernel

@[expose] def csResume : List LoopCapTag :=
  [.hCap, .hCap, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn]

theorem cert_resume (S : Setup) (M K : ℕ) :
    certPairOK csResume
      (.cons stShpRaw (.cons (kiPauseShp 14563)
        (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (.cons stShpHon (.cons (kiPauseShp 64)
        (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyResume
      (canonX (pqPrimToAuthC (resume2G S M K))) = true := by
  rw [certPairOK_congr_erase _ _ _ _ _ _ _ (canonX (pqPrimToAuthC (resume2G kiS0 0 0)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_resume2G S M K,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  decide +kernel

/-! ## 2a. `exactX ≤ dynX` Bridge on `kiPrJ` & `RespLeaf` Extraction -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts
