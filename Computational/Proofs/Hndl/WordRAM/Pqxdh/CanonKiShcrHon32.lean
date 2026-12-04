/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit

/-!
# 32-Byte Honest `shcr` Shape & Per-Query Budget Certification (`CanonKiShcrHon32`)

Untrusted, proof-side only (`std3` axioms only). Refines `PqCanonKiShcrCerts` from 64-byte to
32-byte honest key shapes (`stShpHon32`, `respBShp32`, `kiHonestQOut32`) and combines them with
`CanonKiHonAt.compSmallB` to certify `kiShcr_honestStep32_at`: on honest `primBaseImpl P` runs,
every `handlePre` continue, `resume`, and `handlePost` output of `canonKiShcrHR2` encodes in
`≤ hybridShcrAnsBudget S t` bits, and `handlePre` pauses only when `hybridShcrAnsBudget S t = 2 ^ 15`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var bundleT drKeyT hdrT keyIndRT pqAtomicOps
  pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename mapComp
  tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE dispatchKeyIndQ finPairToNatE finTripleToNatE initPayToNatE keyIndCoreFuels ren2
   ren3 ren4 ren5 roAvlTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 shcrActiveGenSpkLeg
   shcrCorruptLeg shcrGenOpkLeg shcrInitPrin1KeyLeg shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg
   shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrInitArmPostKH shcrInitArmPreKH)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (wireEval_clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK CompHooks DXRes
  EnvBShp EnvBShpOK FuelPoly LoopCapTag OpHook compLoopCaps evalCompDXG evalExprDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok capShp
  sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (BShp.le_ok CapsOK CompHooksOK
  evalCompDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (KeyIndRespShort
  keyIndResp_encode_len_le_18000)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampPhase1 clampPhase3
  pqPrimToAuthC_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (L_ki bShpOK_bytesBot_of_leafLen
  canonX_compRename canonX_eq_canonAuthPrimC init_roAvl_bShpOK init_shcrSt_bShpOK
  isKiCapTag keyIndQ_respLeaf116508 mem_gsupp_bind_inv_ki mem_gsupp_pure_ki
  supportWhere_reSampC_sub_gsupp_hon wireEval_canonX_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (accArmPost2G bytesBot canonX csAccPost csInitPost
  csInitPre csResume eraseLoopsC eraseLoopsC_canonX eraseLoopsC_pqPrimToAuthC eraseLoopsE
  erase_accArmPost2G erase_initArmPost2G erase_initArmPre2G erase_resume2G erase_roArm2G
  evalCompDXG_eraseLoopsC initArmPost2G initArmPre2G kiHonestSiteD kiPauseShp kiRawHonestAns kiS0
  kiShcrStShp resume2G roArm2G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_hw0 queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  gsupp_canonKiPrim_subset kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res
  shcrKH_clampPhase1_inRange wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal (KiHonPull)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (canonKiShcrHR2_post_eq
  canonKiShcrHR2_pre_eq canonKiShcrHR2_res_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (EnvSmallVal SmallTagKeyIndResp compSmallB
  exprSmallB exprSmallCore hasKiR hasKiR_shcrSt hybridShcrAnsBudget isSmallKeyIndQuery
  keyIndRespShort_encode_len_le_hybrid smallRespVal_of_not_hasKiR
  smallTag_of_compSmallB_prod)

private theorem exprSmallCore_eraseLoopsE :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (tail : Option ℕ) (e : Expr pqAtomicOps Γ t),
      exprSmallCore tail (eraseLoopsE e) = exprSmallCore tail e := by
  intro Γ t tail e
  induction e generalizing tail with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | add _ _ | sub _ _ | mulK _ _ | divK _ _
  | modK _ _ | lt _ _ | eqN _ _ | and _ _ | not _ | len _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _
  | foldrB _ _ _ _ =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE]
  | fst a iha | snd a iha | some a iha | inl a iha | inr a iha | tconst a iha =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, iha]
  | take _ l _ ihl =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihl]
  | tget m _ ihm _ =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihm]
  | pair a b iha ihb | cons a b iha ihb | appendL _ a b iha ihb | ite _ a b _ iha ihb =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, iha, ihb]
  | tset m _ a ihm _ iha =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihm, iha]
  | letE x b ihx ihb =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihx, ihb]
  | caseOpt x n s ihx ihn ihs | caseSum x n s ihx ihn ihs =>
    cases tail <;> simp [exprSmallCore, eraseLoopsE, ihx, ihn, ihs]

private theorem compSmallB_eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB (eraseLoopsC c) = compSmallB c := by
  intro Γ t c
  induction c with
  | ret _ =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [eraseLoopsC, exprSmallB, exprSmallCore_eraseLoopsE]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [eraseLoopsC, ih1, ih2]
  | caseOpt _ _ _ ihn ihs | caseSum _ _ _ ihn ihs =>
    unfold compSmallB; split_ifs
    · rfl
    · simp only [eraseLoopsC, exprSmallB, exprSmallCore_eraseLoopsE, ihn, ihs]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    unfold compSmallB; split_ifs <;> rfl

private theorem compSmallB_mapQueryComp_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB c = true →
      compSmallB (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp fQ c) = true := by
  intro Γ t c
  induction c with
  | ret _ =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp] at hc ⊢
    split_ifs at hc ⊢ <;> exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih1 hc.1.2⟩, ih2 hc.2⟩
  | anyM _ _ _ =>
    intro _; rfl
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro hc; dsimp only [compSmallB] at hc; split_ifs at hc with hK
    unfold compSmallB; simp [hK]

private theorem compSmallB_pqPrimToAuthC_loc :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      compSmallB c = true →
      compSmallB (pqPrimToAuthC c) = true := by
  intro Γ t c
  induction c with
  | ret _ =>
    intro hc; simp only [compSmallB, pqPrimToAuthC] at hc ⊢
    split_ifs at hc ⊢ <;> exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, pqPrimToAuthC] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro hc; simp only [compSmallB, pqPrimToAuthC] at hc ⊢
    split_ifs at hc ⊢
    · rfl
    · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih1 hc.1.2⟩, ih2 hc.2⟩
  | anyM _ _ _ =>
    intro _; rfl
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    intro hc; dsimp only [compSmallB] at hc; split_ifs at hc with hK
    unfold compSmallB; simp [hK]

private theorem compSmallB_canonX_prim {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (hc : compSmallB c = true) :
    compSmallB (canonX (pqPrimToAuthC c)) = true :=
  compSmallB_mapQueryComp_loc _ _ (compSmallB_pqPrimToAuthC_loc c hc)

/-! ## §5. 32-Byte Honest `shcr` Shape Certification (`kiShcr_honestStep32_at`) -/

/-- Honest primitive output shapes refined to 32-byte keys (64 bytes strictly for `sigSign`). -/
private def kiHonestQOut32 : (g : pqAuthPrimIface.Tag) → BShp (pqAuthPrimIface.dom g) →
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g))
  | .inl (.sigSign _), _ => some (.zero, ⟨64, 0⟩)
  | .inl .kemKeyGen, _ => some (.zero, (⟨1568, 0⟩, ⟨3168, 0⟩))
  | .inl .kemEncaps, _ => some (.zero, (⟨32, 0⟩, ⟨1568, 0⟩))
  | .inl _, _ => some (.zero, capShp 32 _)
  | .inr _, _ => none

private def kiHonestCH32 : CompHooks pqAuthPrimIface :=
  ⟨Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore.auCkSOut, kiHonestQOut32⟩

private theorem kiHonestCH32_ok (F : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.AuthKindFuels)
    (M L : ℕ) :
    CompHooksOK F M L kiRawHonestAns kiHonestSiteD kiHonestCH32 := by
  refine ⟨fun s sh r hr x _ => ?_, fun g sh r hr x _ => ?_⟩
  · cases s with
    | bool =>
      simp only [kiHonestCH32, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore.auCkSOut,
        Option.some.injEq] at hr; subst hr
      exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun _ _ => trivial⟩
    | index N =>
      simp only [kiHonestCH32, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore.auCkSOut,
        Option.some.injEq] at hr; subst hr
      exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun y hy => by
        have := sampleIndex_le N y hy; show y ≤ N + 0 * L; simpa using this⟩
    | base b =>
      simp only [kiHonestCH32, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore.auCkSOut,
        Option.some.injEq] at hr; subst hr
      refine ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun y _ => ?_⟩
      cases b <;> trivial
  · rcases g with pt | ft
    · cases pt with
      | x25519 | x25519Base | pow8 | sigPkGen =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy; show y.length ≤ 32 + 0 * L; omega
      | sigSign _ =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy; show y.length ≤ 64 + 0 * L; omega
      | isCanonical | sigVerify _ =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        exact ⟨Nat.zero_le _, fun _ _ => trivial⟩
      | kemKeyGen =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy
        exact ⟨by show y.1.length ≤ 1568 + 0 * L; omega, by show y.2.length ≤ 3168 + 0 * L; omega⟩
      | kemEncaps =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy p hp => ?_⟩
        obtain ⟨h1, h2⟩ := hy p hp
        exact ⟨by show p.1.length ≤ 32 + 0 * L; omega, by show p.2.length ≤ 1568 + 0 * L; omega⟩
      | kemDecaps =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy p hp => ?_⟩
        have h1 := hy p hp; show p.length ≤ 32 + 0 * L; omega
      | hkdfDerive96 _ =>
        simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr
        refine ⟨Nat.zero_le _, fun y hy => ?_⟩
        dsimp only [kiRawHonestAns] at hy
        exact ⟨by show y.1.length ≤ 32 + 0 * L; omega,
          by show y.2.1.length ≤ 32 + 0 * L; omega,
          by show y.2.2.length ≤ 32 + 0 * L; omega⟩
    · simp [kiHonestCH32, kiHonestQOut32] at hr

/-- 32-byte nominal response shape (`1568` for Kyber pk/ct, `64` for XEdDSA signatures, `32` for
all other byte fields). -/
private def respBShp32 : (t : Ty pqAtomicSig) → BShp t
  | .base (.pbytes m) | .base (.bytes m) =>
    if m.val = 1568 then ⟨1568, 0⟩ else if m.val = 64 then ⟨64, 0⟩ else ⟨32, 0⟩
  | .base _ => ⟨0, 0⟩
  | .nat => none
  | .prod t u | .sum t u => (respBShp32 t, respBShp32 u)
  | .opt t | .list t | .tbl t => respBShp32 t
  | .unit | .bool => ()

/-- 32-byte honest `shcrKindStTy` shape (identical to `kiShcrStShp 32 1568 3168` except `64`-byte
`spkSig` and `pqspkSig` fields in `spkBundles`). -/
private def stShpHon32 : BShp shcrKindStTy :=
  let c0 : BLin := ⟨0, 0⟩
  let c32 : BLin := ⟨32, 0⟩
  let c64 : BLin := ⟨64, 0⟩
  let c1568 : BLin := ⟨1568, 0⟩
  let c3168 : BLin := ⟨3168, 0⟩
  let cSecQ : BLin := ⟨32 + 5 * 32, 1⟩
  let cQ : BLin := ⟨0, 1⟩
  let cChosen : BLin := ⟨1568, 1⟩
  let dkShp : BShp (drKeyT (ℓ := 0) (Pt := Empty)) := bytesBot c32 _
  let sidShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sessionIdTy) := bytesBot c0 _
  let hdrInitShp : BShp (hdrT (ℓ := 0) (Pt := Empty)) := (c32, (c32, (c0, (c0, (c0, c1568)))))
  let hdrRespShp : BShp (hdrT (ℓ := 0) (Pt := Empty)) := bytesBot cQ _
  let prinShp :
      BShp (embedTy (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy)) :=
    bytesBot c32 _
  let spkShp : BShp (embedTy (.prod (.prod .nat .nat)
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy)) :=
    ((none, none), (c32, (c32, (c64, (c3168, (c1568, (c64, ())))))))
  let opkShp : BShp (embedTy (.prod (.prod .nat (.prod .nat .nat))
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.opkEntryTy)) :=
    bytesBot c32 _
  let sessShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy) :=
    (sidShp, (none, (c32, (c32, (c32, (cQ, ((), ((), ((), (c32, ((),
      (dkShp, (dkShp, (hdrInitShp, ((), ())))))))))))))))
  let respShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy) :=
    (sidShp, (c32, (c32, (c32, (c1568, (hdrRespShp, ((), (dkShp, (dkShp, ((), ()))))))))))
  let baseShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy) :=
    ((), (prinShp, (spkShp, (opkShp, (sessShp, (respShp,
      (bytesBot c0 _, (bytesBot c0 _, (bytesBot cQ _,
        ((cSecQ, dkShp), (⟨32, 1⟩, ⟨32, 1⟩)))))))))))
  let initRecShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initRecTy) :=
    (none, (sidShp, (cQ, (c1568, c32))))
  let recvRecShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.recvRecTy) :=
    (none, (none, (none, (c1568, (c3168, (cQ, c32))))))
  let shcrShp : BShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy) :=
    (baseShp, ((none, none), (⟨1568, 0⟩, (⟨3168, 0⟩, (none,
      (initRecShp, (recvRecShp, (none, cChosen))))))))
  let avlShp : BShp roAvlTy := (none, (none, ((cSecQ, dkShp), (none, (none, none)))))
  (shcrShp, avlShp)

/-- 32-byte honest `shcr` state shape invariant. -/
def KiStHon32 (s : shcrKindStTy.denote) : Prop := BShpOK L_ki shcrKindStTy stShpHon32 s

/-- 32-byte honest `shcr` paused-state shape invariant. -/
def KiPauseHon32 (pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote) : Prop :=
  BShpOK L_ki _ (kiPauseShp 32) pv

/-- Every `respBShp32` response without `.dhSecretsResp` satisfies `KeyIndRespShort`. -/
private theorem keyIndRespShort_of_respBShp32 {r : (keyIndRT (ℓ := 0) (Pt := Empty)).denote}
    (hno : NoDhSecretsKeyInd r)
    (h32 : BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) r) :
    KeyIndRespShort r := by
  have hB : ∀ {k : ℕ+} {x : Bytes},
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.baseOK L_ki (.pbytes k) ⟨k.val, 0⟩ x →
        x.length ≤ k.val := fun hx => by
    simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.baseOK, BLin.eval] using hx
  rcases r with ⟨⟩ | ⟨a, b⟩ | pk | ⟨a, b⟩ |
    ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩ |
    ⟨ik, ek, spkId, opk?, kId, ct⟩ | ⟨⟨rk, ck, pqk⟩, ⟨ik, ek, spkId, opk?, kId, ct⟩⟩ |
    ⟨⟩ | ⟨rk, ck, pqk⟩ | dh | sk
  · trivial
  · have h := h32.2 _ rfl |>.1 _ rfl; exact ⟨hB h.1, hB h.2⟩
  · have h := h32.2 _ rfl |>.2 _ rfl |>.1 _ rfl; exact hB h
  · have h := h32.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl; exact ⟨hB h.1, hB h.2⟩
  · have h := h32.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl
    refine ⟨hB h.1, hB h.2.2.1, hB h.2.2.2.1, fun p hp => ?_, hB h.2.2.2.2.2.2.1, hB h.2.2.2.2.2.2.2⟩
    rcases opkB? with _ | ⟨oid, opk⟩
    · cases hp
    · cases hp; exact hB (h.2.2.2.2.1 (oid, opk) rfl).2
  · have h := h32.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl
    exact ⟨hB h.1, hB h.2.1, hB h.2.2.2.2.2⟩
  · have h := h32.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl
    exact ⟨⟨hB h.1.1, hB h.1.2.1, hB h.1.2.2⟩, ⟨hB h.2.1, hB h.2.2.1, hB h.2.2.2.2.2.2⟩⟩
  · trivial
  · have h := h32.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl
    exact ⟨hB h.1, hB h.2.1, hB h.2.2⟩
  · exact hno.elim
  · have h := h32.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
    exact hB h

private def certHon32OK {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (out : BShp t)
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Bool :=
  match evalCompDXG auMkOpH kiHonestCH32 cs sh c with
  | some (_, s, []) => BShp.le t s out
  | _ => false

private theorem certHon32OK_congr_erase {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (out : BShp t)
    (c c₀ : Comp pqAtomicOps pqAuthPrimIface Γ t) (he : eraseLoopsC c = eraseLoopsC c₀) :
    certHon32OK cs sh out c = certHon32OK cs sh out c₀ := by
  unfold certHon32OK
  rw [← evalCompDXG_eraseLoopsC auMkOpH kiHonestCH32 cs sh c, he,
      evalCompDXG_eraseLoopsC auMkOpH kiHonestCH32 cs sh c₀]

private theorem popCap_len_loc {cs : List LoopCapTag} {pc : LoopCapTag × List LoopCapTag}
    (h : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.popCap cs = some pc) :
    cs.length = 1 + pc.2.length := by
  cases cs with
  | nil => simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.popCap] at h
  | cons _ _ =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.popCap, Option.some.injEq] at h
    subst h; simp [Nat.add_comm]

set_option linter.unusedSimpArgs false in
private theorem evalExprDXG_len_loc (H : OpHook) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ t) (r : DXRes t),
      evalExprDXG H cs sh e = some r →
      cs.length = (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps e).length + r.2.2.length := by
  intro Γ t cs sh e
  induction e generalizing cs with
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro r h; simp only [evalExprDXG, Option.some.injEq] at h; subst h
    simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rfl⟩ := h
    simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps] using ih cs sh ra ha
  | op _ a ih =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, _, _, rfl⟩ := h
    simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps] using ih cs sh ra ha
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    have h1 := iha cs sh ra ha; have h2 := ihb ra.2.2 sh rb hb
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]; omega
  | letE _ _ iha ihb =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    have h1 := iha cs sh ra ha; have h2 := ihb ra.2.2 (.cons ra.2.1 sh) rb hb
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]; omega
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
    have h1 := iha cs sh ra ha; have h2 := ihb ra.2.2 sh rb hb; have h3 := ihc rb.2.2 sh rc hc
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]; omega
  | caseOpt _ _ _ iha ihb ihc =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
    have h1 := iha cs sh ra ha; have h2 := ihb ra.2.2 sh rb hb; have h3 := ihc rb.2.2 (.cons ra.2.1 sh) rc hc
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]; omega
  | caseSum _ _ _ iha ihb ihc =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
    have h1 := iha cs sh ra ha; have h2 := ihb ra.2.2 (.cons ra.2.1.1 sh) rb hb; have h3 := ihc rb.2.2 (.cons ra.2.1.2 sh) rc hc
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]; omega
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rp, hp, _, _, rfl⟩ := h
    have h0 := popCap_len_loc hpc; have h1 := ihl pc.2 sh rl hl; have h2 := ihp rl.2.2 (.cons rl.2.1 sh) rp hp
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_cons, List.length_append]; omega
  | foldrB _ _ _ _ ihl ihz ihf =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rz, hz, _, _, rf, hf, _, _, _, _, rfl⟩ := h
    have h0 := popCap_len_loc hpc; have h1 := ihl pc.2 sh rl hl; have h2 := ihz rl.2.2 sh rz hz; have h3 := ihf rz.2.2 _ rf hf
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_cons, List.length_append]; omega

set_option linter.unusedSimpArgs false in
private theorem evalCompDXG_len_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (H : OpHook) (CH : CompHooks I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (c : Comp pqAtomicOps I Γ t) (r : DXRes t),
      evalCompDXG H CH cs sh c = some r →
      cs.length = (compLoopCaps c).length + r.2.2.length := by
  intro Γ t cs sh c
  induction c generalizing cs with
  | ret e => intro r h; exact evalExprDXG_len_loc H cs sh e r h
  | sample _ e | query _ e =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, he, _, _, rfl⟩ := h; exact evalExprDXG_len_loc H cs sh e re he
  | bind _ _ ihc ihk =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rc, hc, rk, hk, rfl⟩ := h
    have h1 := ihc cs sh rc hc; have h2 := ihk rc.2.2 (.cons rc.2.1 sh) rk hk
    simp only [compLoopCaps, List.length_append]; omega
  | ite b _ _ ihc ihd =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rb, hb, rc, hc, rd, hd, rfl⟩ := h
    have h1 := evalExprDXG_len_loc H cs sh b rb hb; have h2 := ihc rb.2.2 sh rc hc; have h3 := ihd rc.2.2 sh rd hd
    simp only [compLoopCaps, List.length_append]; omega
  | caseOpt e _ _ ihn ihs =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, he, rn, hn, rs, hs, rfl⟩ := h
    have h1 := evalExprDXG_len_loc H cs sh e re he; have h2 := ihn re.2.2 sh rn hn; have h3 := ihs rn.2.2 (.cons re.2.1 sh) rs hs
    simp only [compLoopCaps, List.length_append]; omega
  | caseSum e _ _ ihl ihr =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, he, rl, hl, rr, hr, rfl⟩ := h
    have h1 := evalExprDXG_len_loc H cs sh e re he; have h2 := ihl re.2.2 (.cons re.2.1.1 sh) rl hl; have h3 := ihr rl.2.2 (.cons re.2.1.2 sh) rr hr
    simp only [compLoopCaps, List.length_append]; omega
  | iter _ e _ ihb =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, re, he, _, _, rb, hb, _, _, _, _, rfl⟩ := h
    have h0 := popCap_len_loc hpc; have h1 := evalExprDXG_len_loc H pc.2 sh e re he; have h2 := ihb re.2.2 _ rb hb
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rp, hp, _, _, rfl⟩ := h
    have h0 := popCap_len_loc hpc; have h1 := evalExprDXG_len_loc H pc.2 sh l rl hl; have h2 := ihp rl.2.2 (.cons rl.2.1 sh) rp hp
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | consumeFirstM _ l _ mk ihp =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rp, hp, rm, hm, _, _, rfl⟩ := h
    have h0 := popCap_len_loc hpc; have h1 := evalExprDXG_len_loc H pc.2 sh l rl hl
    have h2 := ihp rl.2.2 (.cons rl.2.1 sh) rp hp; have h3 := evalExprDXG_len_loc H rp.2.2 _ mk rm hm
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | foldM _ l z _ ihf =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rz, hz, _, _, rf, hf, _, _, _, _, rfl⟩ := h
    have h0 := popCap_len_loc hpc; have h1 := evalExprDXG_len_loc H pc.2 sh l rl hl
    have h2 := evalExprDXG_len_loc H rl.2.2 sh z rz hz; have h3 := ihf rz.2.2 _ rf hf
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega

private theorem le_foldr_max_loc {k : ℕ} {Ks : List ℕ} (h : k ∈ Ks) : k ≤ Ks.foldr max 0 := by
  induction Ks with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private theorem capsOK_big_aux_loc (M : ℕ) :
    ∀ (Ks : List ℕ) (cs : List LoopCapTag),
      Ks.length = cs.length → (∀ k ∈ Ks, k ≤ M) → cs.all isKiCapTag = true →
      CapsOK ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M (Ks ++ []) cs
  | [], [], _, _, _ => trivial
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | k :: Ks, tg :: cs, hl, hM, hcs => by
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    have hkM : k ≤ M := hM k (List.mem_cons_self ..)
    have hrest := capsOK_big_aux_loc M Ks cs (Nat.succ.inj hl)
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hcs.2
    cases tg with
    | kOn => exact ⟨hkM, hrest⟩
    | hCap =>
      refine ⟨hkM.trans ?_, hrest⟩
      unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap
        _root_.ReductionDsl.bits
      dsimp only
      rw [Nat.log_pow (by decide : 1 < 2)]; omega
    | _ => simp [isKiCapTag] at hcs

private theorem certHon32OK_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cs : List LoopCapTag} {sh : EnvBShp Γ} {out : BShp t}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hc : certHon32OK cs sh out c = true) (hcs : cs.all isKiCapTag = true)
    (ρ : Env Γ) (hρ : EnvBShpOK L_ki sh ρ) :
    ∀ y ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ), BShpOK L_ki t out y := by
  unfold certHon32OK at hc
  split at hc
  · rename_i p s hev
    have hlen : (compLoopCaps c).length = cs.length := by
      simpa using (evalCompDXG_len_loc auMkOpH kiHonestCH32 cs sh c (p, s, []) hev).symm
    let M := (compLoopCaps c).foldr max 0
    have hk : CapsOK ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M (compLoopCaps c ++ []) cs :=
      capsOK_big_aux_loc M (compLoopCaps c) cs hlen (fun _ hmem => le_foldr_max_loc hmem) hcs
    have hs := (evalCompDXG_sound ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M L_ki kiRawHonestAns kiHonestSiteD
      auMkOpH (auMkOpH_ok _ M L_ki (by decide)) kiHonestCH32 (kiHonestCH32_ok _ M L_ki)
      c cs sh (p, s, []) hev [] hk).2 ρ hρ
    intro y hy; exact BShp.le_ok L_ki t s out y hc (hs.2 y hy)
  · simp at hc

private def legCert32OK {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (cs : List LoopCapTag)
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS) : Bool :=
  certHon32OK cs
    (.cons stShpHon32.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil))
    (respBShp32 _, stShpHon32.1)
    (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd leg)))

private theorem legCert32OK_congr {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (cs : List LoopCapTag)
    (leg leg₀ : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (he : eraseLoopsC (mapComp tlPrimKeyInd leg) = eraseLoopsC (mapComp tlPrimKeyInd leg₀)) :
    legCert32OK cs leg = legCert32OK cs leg₀ := by
  unfold legCert32OK
  refine certHon32OK_congr_erase _ _ _ _ _ ?_
  rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, he,
      ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX]

private theorem cert32_initPrin (M : ℕ) : legCert32OK [.kOn] (shcrInitPrin1KeyLeg M) = true := by
  rw [legCert32OK_congr [.kOn] (shcrInitPrin1KeyLeg M) (shcrInitPrin1KeyLeg 0) rfl]; decide +kernel

private theorem cert32_corrupt (M : ℕ) : legCert32OK [.kOn, .kOn] (shcrCorruptLeg M) = true := by
  rw [legCert32OK_congr [.kOn, .kOn] (shcrCorruptLeg M) (shcrCorruptLeg 0) rfl]; decide +kernel

private theorem cert32_genSpk (S : Setup) (M : ℕ) :
    legCert32OK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrActiveGenSpkLeg S M) = true := by
  rw [legCert32OK_congr _ (shcrActiveGenSpkLeg S M) (shcrActiveGenSpkLeg kiS0 0) rfl]; decide +kernel

private theorem cert32_genOpk (M : ℕ) : legCert32OK [.kOn] (shcrGenOpkLeg M) = true := by
  rw [legCert32OK_congr [.kOn] (shcrGenOpkLeg M) (shcrGenOpkLeg 0) rfl]; decide +kernel

private theorem cert32_test (M : ℕ) :
    legCert32OK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrTestLeg M) = true := by
  rw [legCert32OK_congr _ (shcrTestLeg M) (shcrTestLeg 0) rfl]; decide +kernel

private theorem cert32_revDh (M : ℕ) : legCert32OK [] (shcrRevDhLeg M) = true := by
  rw [legCert32OK_congr [] (shcrRevDhLeg M) (shcrRevDhLeg 0) rfl]; decide +kernel

private theorem cert32_revSess (M : ℕ) :
    legCert32OK [.kOn, .kOn, .kOn, .kOn] (shcrRevSessLeg M) = true := by
  rw [legCert32OK_congr _ (shcrRevSessLeg M) (shcrRevSessLeg 0) rfl]; decide +kernel

private theorem cert32_regKey : legCert32OK [] shcrRegKeyLeg = true := by decide +kernel

private theorem cert32_revSpk (M : ℕ) : legCert32OK [.kOn, .kOn] (shcrRevSpkLeg M) = true := by
  rw [legCert32OK_congr _ (shcrRevSpkLeg M) (shcrRevSpkLeg 0) rfl]; decide +kernel

private theorem cert32_roArm2 (K : ℕ) :
    certHon32OK [.hCap, .hCap] (.cons (⟨0, 1⟩ : BLin) (.cons stShpHon32 .nil))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (roArm2G K))) = true := by
  rw [certHon32OK_congr_erase _ _ _ _ (canonX (pqPrimToAuthC (roArm2G 0)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_roArm2G,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  decide +kernel

private theorem cert32_initPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certHon32OK csInitPost
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy))
        (.cons stShpHon32 .nil))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (initArmPost2G S M K opk))) = true := by
  rw [certHon32OK_congr_erase _ _ _ _ (canonX (pqPrimToAuthC (initArmPost2G kiS0 0 0 opk)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_initArmPost2G S M K opk,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  cases opk <;> decide +kernel

private theorem cert32_initPre (S : Setup) (M K : ℕ) (opk : Bool) :
    certHon32OK csInitPre
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy))
        (.cons stShpHon32 .nil))
      ((respBShp32 _, stShpHon32), (⟨1568, 1⟩, (kiPauseShp 32, stShpHon32)))
      (canonX (pqPrimToAuthC (initArmPre2G S M K opk))) = true := by
  rw [certHon32OK_congr_erase _ _ _ _ (canonX (pqPrimToAuthC (initArmPre2G kiS0 0 0 opk)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_initArmPre2G S M K opk,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  cases opk <;> decide +kernel

private theorem cert32_accPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certHon32OK (csAccPost opk)
      (.cons (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy))
        (.cons stShpHon32 .nil))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (accArmPost2G S M K opk))) = true := by
  rw [certHon32OK_congr_erase _ _ _ _ (canonX (pqPrimToAuthC (accArmPost2G kiS0 0 0 opk)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_accArmPost2G S M K opk,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  cases opk <;> decide +kernel

private theorem cert32_resume (S : Setup) (M K : ℕ) :
    certHon32OK csResume
      (.cons stShpHon32 (.cons (kiPauseShp 32)
        (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (resume2G S M K))) = true := by
  rw [certHon32OK_congr_erase _ _ _ _ (canonX (pqPrimToAuthC (resume2G kiS0 0 0)))
    (by rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, erase_resume2G S M K,
            ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])]
  decide +kernel

-- Small-tag certificates for all 11 small arms of `shcr`
private theorem small_shcr_initPrin (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_corrupt (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrCorruptLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrCorruptLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrCorruptLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_genOpk (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrGenOpkLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrGenOpkLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrGenOpkLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_test (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrTestLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrTestLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrTestLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_revDh (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrRevDhLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrRevDhLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrRevDhLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_revSess (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrRevSessLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrRevSessLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrRevSessLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_regKey :
    compSmallB (mapComp tlPrimKeyInd shcrRegKeyLeg) = true := by decide +kernel

private theorem small_shcr_revSpk (M : ℕ) :
    compSmallB (mapComp tlPrimKeyInd (shcrRevSpkLeg M)) = true := by
  rw [← compSmallB_eraseLoopsC]
  have he : eraseLoopsC (mapComp tlPrimKeyInd (shcrRevSpkLeg M)) =
    eraseLoopsC (mapComp tlPrimKeyInd (shcrRevSpkLeg 0)) := rfl
  rw [he]; decide +kernel

private theorem small_shcr_roArm2 (K : ℕ) : compSmallB (roArm2G K) = true := by
  rw [← compSmallB_eraseLoopsC, erase_roArm2G K]; decide +kernel

private theorem small_shcr_accPost (S : Setup) (M K : ℕ) (opk : Bool) :
    compSmallB (accArmPost2G S M K opk) = true := by
  rw [← compSmallB_eraseLoopsC, erase_accArmPost2G S M K opk]; cases opk <;> decide +kernel

private theorem init_bShpOK32 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (x : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).init (.cons x .nil)),
      KiStHon32 v.2 := by
  intro v hv
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap
    (clampPhase1 (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.shcr1KeyKindInitC S b))
    (shcrKH_clampPhase1_inRange S b) (.cons x .nil) hv
  rw [wireEval_clampPhase1] at hv0
  let x' := clampFixedVal (.prod (PB 1568) (PB 3168)) x
  have hx1 : x'.1.length ≤ 1568 := List.length_take_le 1568 x.1
  have hx2 : x'.2.length ≤ 3168 := List.length_take_le 3168 x.2
  dsimp only [Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.shcr1KeyKindInitC, wireEval] at hv0
  obtain ⟨u, hu, hv1⟩ := mem_gsupp_bind_inv_ki _ hv0
  have heq := mem_gsupp_pure_ki hv1; subst heq
  have hLe : BShp.le shcrKindStTy (kiShcrStShp 32 1568 3168) stShpHon32 = true := by decide
  have havl := init_roAvl_bShpOK 32 1568 3168 (.cons u (.cons x' .nil))
  have hBase : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)
      (kiShcrStShp 32 1568 3168).1 u.2 := by
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.shcr1KeyKindBaseInit] at hu
    split_ifs at hu with h0
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
        Computational.Proofs.SignalPqxdh.AtomicLift.mapComp, wireEval] at hu
      obtain ⟨bb, _, hu'⟩ := mem_gsupp_bind_inv_ki _ hu
      cases mem_gsupp_pure_ki hu'
      exact init_shcrSt_bShpOK 32 1568 3168 bb none _ x'.1 x'.2 hx1 hx2
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
        Computational.Proofs.SignalPqxdh.AtomicLift.mapComp, wireEval] at hu
      obtain ⟨i1, _, hu1⟩ := mem_gsupp_bind_inv_ki _ hu
      obtain ⟨i2, _, hu2⟩ := mem_gsupp_bind_inv_ki _ hu1
      obtain ⟨bb, _, hu3⟩ := mem_gsupp_bind_inv_ki _ hu2
      cases mem_gsupp_pure_ki hu3
      exact init_shcrSt_bShpOK 32 1568 3168 bb (some (i1, 0)) i2 x'.1 x'.2 hx1 hx2
  exact BShp.le_ok L_ki shcrKindStTy (kiShcrStShp 32 1568 3168) stShpHon32 _ hLe ⟨hBase, havl⟩

-- Small local copies of the `wireEval` arm-reduction helpers from `PqCanonKiShcrArms`
private def renHead1_loc {T0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
    ∀ {a : Ty pqAtomicSig}, Var [T0] a → Var (T0 :: Γ) a
  | _, .zero => .zero

private theorem roShadow_eq_bind_loc (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ _) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    roShadowQueryC tlPrimKeyInd cap roListE tblE secE =
      .bind (.ret (.pair roListE (.pair tblE (.pair secE (aop (.pbytesToBytes 192) secE)))))
        (compRename renHead1_loc
          (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C cap
              (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
            (.caseOpt (.fst .v0)
              (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC rfl)
                (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC cap
                    (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0)
                  (.ret (.pair .v1 (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
              (.ret (.pair .v0 (.pair (.fst .v2) (.fst (.snd .v2)))))))) := rfl

private theorem wireEval_roShadow_congr_loc (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (roL₁ : Expr pqAtomicOps Γ₁ _) (tbl₁ : Expr pqAtomicOps Γ₁ roAvlTy) (sec₁ : Expr pqAtomicOps Γ₁ (PB 192))
    (roL₂ : Expr pqAtomicOps Γ₂ _) (tbl₂ : Expr pqAtomicOps Γ₂ roAvlTy) (sec₂ : Expr pqAtomicOps Γ₂ (PB 192))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (h1 : roL₁.eval ρ₁ = roL₂.eval ρ₂) (h2 : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (h3 : sec₁.eval ρ₁ = sec₂.eval ρ₂) :
    wireEval (canonX (pqPrimToAuthC (roShadowQueryC tlPrimKeyInd cap roL₁ tbl₁ sec₁))) ρ₁ =
      wireEval (canonX (pqPrimToAuthC (roShadowQueryC tlPrimKeyInd cap roL₂ tbl₂ sec₂))) ρ₂ := by
  rw [roShadow_eq_bind_loc cap roL₁ tbl₁ sec₁, roShadow_eq_bind_loc cap roL₂ tbl₂ sec₂]
  let hdr₁ := (Expr.pair roL₁ (.pair tbl₁ (.pair sec₁ (aop (.pbytesToBytes 192) sec₁)))).eval ρ₁
  let hdr₂ := (Expr.pair roL₂ (.pair tbl₂ (.pair sec₂ (aop (.pbytesToBytes 192) sec₂)))).eval ρ₂
  have hhdr : hdr₁ = hdr₂ := by dsimp only [hdr₁, hdr₂, aop, Expr.eval]; rw [h1, h2, h3]
  change (pure hdr₁ >>= fun z => wireEval (canonX (pqPrimToAuthC (compRename _ _))) (.cons z ρ₁)) =
    (pure hdr₂ >>= fun z => wireEval (canonX (pqPrimToAuthC (compRename _ _))) (.cons z ρ₂))
  rw [pure_bind, pure_bind, hhdr]
  exact (wireEval_canonX_rename _ _ (.cons hdr₂ .nil) (.cons hdr₂ ρ₁) (fun | .zero => rfl)).trans
    (wireEval_canonX_rename _ _ (.cons hdr₂ .nil) (.cons hdr₂ ρ₂) (fun | .zero => rfl)).symm

private theorem wireEval_runAt2_loc {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqPrimIface [A, B] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt2 aE bE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c)) (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  unfold runAt2
  have haE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  change (pure (bE.eval ρ) >>= fun b =>
      pure ((exprRename .succ aE).eval (.cons b ρ)) >>= fun a =>
        wireEval (canonX (pqPrimToAuthC (compRename ren2 c))) (.cons a (.cons b ρ))) = _
  rw [pure_bind, pure_bind, haE]
  exact wireEval_canonX_rename ren2 c _ _ (fun | .zero => rfl | .succ .zero => rfl)

private theorem wireEval_runAt3_loc {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt3 aE bE cE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c))
        (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) := by
  unfold runAt3
  let cv := cE.eval ρ; let bv := bE.eval ρ
  have hbE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval bE .succ ρ (.cons cv ρ) (fun _ => rfl)
  have haE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval aE (fun v => .succ (.succ v)) ρ (.cons bv (.cons cv ρ)) (fun _ => rfl)
  change (pure cv >>= fun c1 => pure ((exprRename .succ bE).eval (.cons c1 ρ)) >>= fun b1 =>
      pure ((exprRename (fun v => .succ (.succ v)) aE).eval (.cons b1 (.cons c1 ρ))) >>= fun a1 =>
        wireEval (canonX (pqPrimToAuthC (compRename ren3 c))) (.cons a1 (.cons b1 (.cons c1 ρ)))) = _
  rw [pure_bind, pure_bind, pure_bind, hbE, haE]
  exact wireEval_canonX_rename ren3 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)

private theorem wireEval_runAt4_loc {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (c : Comp pqAtomicOps pqPrimIface [A, B, C, D] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt4 aE bE cE dE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c))
        (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) := by
  unfold runAt4
  let dv := dE.eval ρ; let cv := cE.eval ρ; let bv := bE.eval ρ
  have hcE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval cE .succ ρ (.cons dv ρ) (fun _ => rfl)
  have hbE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval bE (fun v => .succ (.succ v)) ρ (.cons cv (.cons dv ρ)) (fun _ => rfl)
  have haE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval aE (fun v => .succ (.succ (.succ v))) ρ (.cons bv (.cons cv (.cons dv ρ))) (fun _ => rfl)
  change (pure dv >>= fun d1 => pure ((exprRename .succ cE).eval (.cons d1 ρ)) >>= fun c1 =>
      pure ((exprRename (fun v => .succ (.succ v)) bE).eval (.cons c1 (.cons d1 ρ))) >>= fun b1 =>
        pure ((exprRename (fun v => .succ (.succ (.succ v))) aE).eval (.cons b1 (.cons c1 (.cons d1 ρ)))) >>= fun a1 =>
          wireEval (canonX (pqPrimToAuthC (compRename ren4 c))) (.cons a1 (.cons b1 (.cons c1 (.cons d1 ρ))))) = _
  rw [pure_bind, pure_bind, pure_bind, pure_bind, hcE, hbE, haE]
  exact wireEval_canonX_rename ren4 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl | .succ (.succ (.succ .zero)) => rfl)

private theorem wireEval_runAt5_loc {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D, E] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt5 aE bE cE dE eE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c))
        (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil))))) := by
  unfold runAt5
  let ev := eE.eval ρ; let dv := dE.eval ρ; let cv := cE.eval ρ; let bv := bE.eval ρ
  have hdE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval dE .succ ρ (.cons ev ρ) (fun _ => rfl)
  have hcE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval cE (fun v => .succ (.succ v)) ρ (.cons dv (.cons ev ρ)) (fun _ => rfl)
  have hbE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval bE (fun v => .succ (.succ (.succ v))) ρ (.cons cv (.cons dv (.cons ev ρ))) (fun _ => rfl)
  have haE := Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval aE (fun v => .succ (.succ (.succ (.succ v)))) ρ (.cons bv (.cons cv (.cons dv (.cons ev ρ)))) (fun _ => rfl)
  change (pure ev >>= fun e1 => pure ((exprRename .succ dE).eval (.cons e1 ρ)) >>= fun d1 =>
      pure ((exprRename (fun v => .succ (.succ v)) cE).eval (.cons d1 (.cons e1 ρ))) >>= fun c1 =>
        pure ((exprRename (fun v => .succ (.succ (.succ v))) bE).eval (.cons c1 (.cons d1 (.cons e1 ρ)))) >>= fun b1 =>
          pure ((exprRename (fun v => .succ (.succ (.succ (.succ v)))) aE).eval (.cons b1 (.cons c1 (.cons d1 (.cons e1 ρ))))) >>= fun a1 =>
            wireEval (canonX (pqPrimToAuthC (compRename ren5 c))) (.cons a1 (.cons b1 (.cons c1 (.cons d1 (.cons e1 ρ)))))) = _
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, hdE, hcE, hbE, haE]
  exact wireEval_canonX_rename ren5 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl | .succ (.succ (.succ (.succ .zero))) => rfl)

private theorem wireEval_canonX_bind_loc {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ A) (k : Comp pqAtomicOps pqPrimIface (A :: Γ) B) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (.bind c k))) ρ =
      (wireEval (canonX (pqPrimToAuthC c)) ρ >>= fun u => wireEval (canonX (pqPrimToAuthC k)) (.cons u ρ)) := rfl

private theorem caseSum_inl_loc {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (l : Comp pqAtomicOps pqPrimIface (A :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Γ) R) (ρ : Env Γ) {a : A.denote} (he : e.eval ρ = .inl a) :
    wireEval (canonX (pqPrimToAuthC (.caseSum e l r))) ρ =
      wireEval (canonX (pqPrimToAuthC l)) (.cons a ρ) := by
  dsimp only [pqPrimToAuthC, canonX, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, wireEval]; rw [he]

private theorem caseSum_inr_loc {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (l : Comp pqAtomicOps pqPrimIface (A :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Γ) R) (ρ : Env Γ) {b : B.denote} (he : e.eval ρ = .inr b) :
    wireEval (canonX (pqPrimToAuthC (.caseSum e l r))) ρ =
      wireEval (canonX (pqPrimToAuthC r)) (.cons b ρ) := by
  dsimp only [pqPrimToAuthC, canonX, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, wireEval]; rw [he]

private theorem caseOpt_none_loc {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt A)) (n : Comp pqAtomicOps pqPrimIface Γ R)
    (s : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (ρ : Env Γ) (he : e.eval ρ = none) :
    wireEval (canonX (pqPrimToAuthC (.caseOpt e n s))) ρ = wireEval (canonX (pqPrimToAuthC n)) ρ := by
  dsimp only [pqPrimToAuthC, canonX, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, wireEval]; rw [he]

private theorem caseOpt_some_loc {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt A)) (n : Comp pqAtomicOps pqPrimIface Γ R)
    (s : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (ρ : Env Γ) {a : A.denote} (he : e.eval ρ = some a) :
    wireEval (canonX (pqPrimToAuthC (.caseOpt e n s))) ρ = wireEval (canonX (pqPrimToAuthC s)) (.cons a ρ) := by
  dsimp only [pqPrimToAuthC, canonX, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, wireEval]; rw [he]

private theorem wk1_wireEval_loc {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (compRename wkRen1 c))) (.cons a (.cons b ρ)) =
      wireEval (canonX (pqPrimToAuthC c)) (.cons a ρ) :=
  wireEval_canonX_rename _ c (.cons a ρ) (.cons a (.cons b ρ)) (fun | .zero => rfl | .succ _ => rfl)

private theorem wireEval_roArmK_loc (S : Setup) (capRo : ℕ)
    (sec : (PB 192).denote) (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    wireEval (canonX (pqPrimToAuthC (shcrRoArmK S capRo))) (.cons sec (.cons s (.cons q .nil))) =
      wireEval (canonX (pqPrimToAuthC (roArm2G capRo))) (.cons sec (.cons s .nil)) := by
  let ρ₁ : Env [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons sec (.cons s (.cons q .nil))
  let ρ₂ : Env [PB 192, shcrKindStTy] := .cons sec (.cons s .nil)
  unfold shcrRoArmK roArm2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
  refine congrArg₂ (· >>= ·) (wireEval_roShadow_congr_loc capRo _ _ _ _ _ _ ρ₁ ρ₂ rfl rfl rfl) (funext fun _ => ?_)
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt3_loc, wireEval_runAt3_loc]
  exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem wireEval_initArmPostKH_loc (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    let p := (initPayToNatE N_s S .v0).eval ρ
    wireEval (canonX (pqPrimToAuthC (shcrInitArmPostKH S K_on capRo N_s opk))) ρ =
      wireEval (canonX (pqPrimToAuthC (initArmPost2G S K_on capRo opk))) (.cons p (.cons s .nil)) := by
  intro ρ p
  let ρ₀ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy] := .cons p (.cons s .nil)
  unfold shcrInitArmPostKH initArmPost2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt2_loc, wireEval_runAt2_loc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | inl _ => rw [caseSum_inl_loc .v0 _ _ _ rfl, caseSum_inl_loc .v0 _ _ _ rfl]; rfl
  | inr mid =>
    let uInr : (Ty.sum ((pqKeyIndCodec S).R.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
      (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy)).denote := .inr mid
    rw [caseSum_inr_loc .v0 _ _ (.cons uInr ρ) (b := mid) rfl,
        caseSum_inr_loc .v0 _ _ (.cons uInr ρ₀) (b := mid) rfl,
        wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
    refine congrArg₂ (· >>= ·)
      (wireEval_roShadow_congr_loc capRo _ _ _ _ _ _ (.cons mid (.cons uInr ρ)) (.cons mid (.cons uInr ρ₀)) rfl rfl rfl)
      (funext fun _ => ?_)
    rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt4_loc, wireEval_runAt4_loc]
    exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem wireEval_initArmPreKH_loc (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    let p := (initPayToNatE N_s S .v0).eval ρ
    wireEval (canonX (pqPrimToAuthC (shcrInitArmPreKH S K_on capRo N_s opk))) ρ =
      wireEval (canonX (pqPrimToAuthC (initArmPre2G S K_on capRo opk))) (.cons p (.cons s .nil)) := by
  intro ρ p
  let ρ₀ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy] := .cons p (.cons s .nil)
  unfold shcrInitArmPreKH initArmPre2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt2_loc, wireEval_runAt2_loc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | some pv =>
    let uSome : (Ty.opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)).denote := some pv
    rw [caseOpt_some_loc .v0 _ _ (.cons uSome ρ) (a := pv) rfl,
        caseOpt_some_loc .v0 _ _ (.cons uSome ρ₀) (a := pv) rfl]; rfl
  | none =>
    let uNone : (Ty.opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)).denote := none
    rw [caseOpt_none_loc .v0 _ _ (.cons uNone ρ) rfl,
        caseOpt_none_loc .v0 _ _ (.cons uNone ρ₀) rfl,
        wireEval_canonX_bind_loc, wireEval_canonX_bind_loc,
        wireEval_canonX_rename wkTop3 (shcrInitArmPostKH S K_on capRo N_s opk) ρ (.cons uNone ρ)
          (fun v => by
            cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
        wireEval_canonX_rename (fun {t} (v : Var [_, _] t) => .succ v)
          (initArmPost2G S K_on capRo opk) ρ₀ (.cons uNone ρ₀) (fun _ => rfl),
        wireEval_initArmPostKH_loc S K_on capRo N_s opk a s q]
    exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem wireEval_accArmPostKH_loc (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    let p := (accPayToNatE N_o S .v0).eval ρ
    wireEval (canonX (pqPrimToAuthC (shcrAccArmPostKH S K_on capRo N_o opk))) ρ =
      wireEval (canonX (pqPrimToAuthC (accArmPost2G S K_on capRo opk))) (.cons p (.cons s .nil)) := by
  intro ρ p
  let ρ₀ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy, shcrKindStTy] := .cons p (.cons s .nil)
  unfold shcrAccArmPostKH accArmPost2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt2_loc, wireEval_runAt2_loc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | none =>
    let uNone : (Ty.opt (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy)).denote := none
    rw [caseOpt_none_loc .v0 _ _ (.cons uNone ρ) rfl, caseOpt_none_loc .v0 _ _ (.cons uNone ρ₀) rfl]; rfl
  | some mid =>
    let uSome : (Ty.opt (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy)).denote := some mid
    rw [caseOpt_some_loc .v0 _ _ (.cons uSome ρ) (a := mid) rfl,
        caseOpt_some_loc .v0 _ _ (.cons uSome ρ₀) (a := mid) rfl,
        wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
    refine congrArg₂ (· >>= ·)
      (wireEval_roShadow_congr_loc capRo _ _ _ _ _ _ (.cons mid (.cons uSome ρ)) (.cons mid (.cons uSome ρ₀)) rfl rfl rfl)
      (funext fun _ => ?_)
    rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt5_loc, wireEval_runAt5_loc]
    exact congrArg (_ >>= ·) (funext fun _ => rfl)

private def wrapPreInl_loc {S : Setup} {A : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy)) :
    Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
            (.prod (PB 1568) (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))) :=
  .bind c (.ret (.inl .v0))

attribute [local irreducible] gsupp supportWhere

private theorem wrapInl_hon_gsupp_loc {S : Setup} {A : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy)}
    {ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q]}
    {v : (Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))).denote}
    (hv : v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC (wrapPreInl_loc c))) ρ)) :
    ∃ u ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC c)) ρ), v = .inl u := by
  unfold wrapPreInl_loc at hv; rw [wireEval_canonX_bind_loc] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv
  exact ⟨u, hu, mem_gsupp_pure_ki hv'⟩

private theorem dispatchKeyIndQ_hon_gsupp_loc (S : Setup) {R : Ty pqAtomicSig}
    (a1 : Comp pqAtomicOps pqPrimIface [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a2 : Comp pqAtomicOps pqPrimIface [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a3 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a4 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a5 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a6 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a7 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a8 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a9 : Comp pqAtomicOps pqPrimIface [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a10 : Comp pqAtomicOps pqPrimIface [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a11 : Comp pqAtomicOps pqPrimIface [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a12 : Comp pqAtomicOps pqPrimIface [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a13 : Comp pqAtomicOps pqPrimIface [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a14 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) {P_hon : R.denote → Prop}
    (h1 : ∀ u, t = .initPrin u → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a1)) (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h2 : ∀ u, t = .corruptIK u → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a2)) (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h3 : ∀ u j, t = .genSPK u j → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a3)) (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h4 : ∀ u j o, t = .genOPK u j o → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a4)) (.cons (u, j, o) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h5 : ∀ u i bu, t = .initiateOPK u i bu → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a5)) (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h6 : ∀ u i bu, t = .initiateNoOPK u i bu → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a6)) (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h7 : ∀ k j o hd, t = .acceptOPK k j o hd → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a7)) (.cons (k, j, o, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h8 : ∀ k j l hd, t = .acceptNoOPK k j l hd → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a8)) (.cons (k, j, l, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h9 : ∀ sid, t = .testSession sid → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a9)) (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h10 : ∀ sec, t = .roQuery sec → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a10)) (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h11 : t = .revealDhSecrets → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a11)) (.cons () (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h12 : ∀ sid, t = .revealSessionKey sid → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a12)) (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h13 : ∀ sk, t = .registerKey sk → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a13)) (.cons sk (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h14 : ∀ u j, t = .revealSpkSk u j → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a14)) (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v) :
    ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (wireEval (canonX (pqPrimToAuthC (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)))
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))), P_hon v := by
  unfold dispatchKeyIndQ
  cases t with
  | initPrin u => rw [caseSum_inl_loc .v1 _ _ _ rfl]; exact h1 u rfl
  | corruptIK u =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl, caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; rw [wk1_wireEval_loc]; exact h2 u rfl
  | genSPK u j =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl, caseSum_inr_loc .v0 _ _ _ rfl, caseSum_inl_loc .v0 _ _ _ rfl]
    dsimp only; iterate 2 rw [wk1_wireEval_loc]
    exact h3 u j rfl
  | genOPK u j o =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl, caseSum_inr_loc .v0 _ _ _ rfl, caseSum_inr_loc .v0 _ _ _ rfl, caseSum_inl_loc .v0 _ _ _ rfl]
    dsimp only; iterate 3 rw [wk1_wireEval_loc]
    exact h4 u j o rfl
  | initiateOPK u i bu =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 3 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 4 rw [wk1_wireEval_loc]
    exact h5 u i bu rfl
  | initiateNoOPK u i bu =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 4 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 5 rw [wk1_wireEval_loc]
    exact h6 u i bu rfl
  | acceptOPK k j o hd =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 5 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 6 rw [wk1_wireEval_loc]
    exact h7 k j o hd rfl
  | acceptNoOPK k j l hd =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 6 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 7 rw [wk1_wireEval_loc]
    exact h8 k j l hd rfl
  | testSession sid =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 7 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 8 rw [wk1_wireEval_loc]
    exact h9 sid rfl
  | roQuery sec =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 8 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 9 rw [wk1_wireEval_loc]
    exact h10 sec rfl
  | revealDhSecrets =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 9 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 10 rw [wk1_wireEval_loc]
    exact h11 rfl
  | revealSessionKey sid =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 10 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 11 rw [wk1_wireEval_loc]
    exact h12 sid rfl
  | registerKey sk =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 11 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    rw [caseSum_inl_loc .v0 _ _ _ rfl]; dsimp only; iterate 12 rw [wk1_wireEval_loc]
    exact h13 sk rfl
  | revealSpkSk u j =>
    rw [caseSum_inr_loc .v1 _ _ _ rfl]; iterate 12 rw [caseSum_inr_loc .v0 _ _ _ rfl]
    dsimp only; iterate 12 rw [wk1_wireEval_loc]
    exact h14 u j rfl

private theorem gsupp_hon_of_hr2_loc {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {lhs : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t}
    {raw raw' : Comp pqAtomicOps pqPrimIface Γ t}
    (hraw : raw = raw')
    (hlhs : lhs = reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC raw)))
    (ρ : Env Γ) {P : t.denote → Prop}
    (h : ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC raw')) ρ), P v) :
    ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval (I := kiPrJ w hw0) lhs ρ), P v := by
  intro v hv
  have hv' : v ∈ supportWhere (KiHonPull hw0)
      (wireEval (I := kiPrJ w hw0) (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC raw))) ρ) := by
    rwa [← hlhs]
  have hQ := queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) raw
  have hv0 := supportWhere_reSampC_sub_gsupp_hon hw0 _ hQ _ hv'
  rw [← canonX_eq_canonAuthPrimC, hraw] at hv0
  exact h v hv0

private theorem liftLeg_hon32 (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {cs : List LoopCapTag}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (hcert : legCert32OK cs leg = true) (hcs : cs.all isKiCapTag = true)
    (hPayK : hasKiR (embedTy P) = false)
    (a : A.denote) (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hpayS : BShpOK L_ki (embedTy P) (bytesBot ⟨0, 1⟩ (embedTy P))
      (payE.eval (.cons a (.cons s (.cons q .nil)))))
    (hsH : KiStHon32 s) :
    ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns
        (wireEval (canonX (pqPrimToAuthC (shcrLiftLegArmK S payE leg))) (.cons a (.cons s (.cons q .nil)))),
      BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) v.1 ∧
      KiStHon32 v.2 ∧
      (compSmallB (mapComp tlPrimKeyInd leg) = true → SmallTagKeyIndResp v.1) := by
  intro v hv
  let ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
  unfold shcrLiftLegArmK at hv; rw [wireEval_canonX_bind_loc] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv
  rw [wireEval_runAt2_loc] at hu
  have hu' := certHon32OK_sound hcert hcs (.cons s.1 (.cons (payE.eval ρ) .nil)) ⟨hsH.1, hpayS, trivial⟩ u hu
  have hvEq : v = (u.1, (u.2, s.2)) := mem_gsupp_pure_ki hv'
  subst hvEq
  refine ⟨hu'.1, ⟨hu'.2, hsH.2⟩, fun hSm => ?_⟩
  have hEnv : EnvSmallVal (.cons s.1 (.cons (payE.eval ρ) .nil)) :=
    ⟨smallRespVal_of_not_hasKiR _ s.1 (by decide), smallRespVal_of_not_hasKiR _ _ hPayK, trivial⟩
  exact smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ hSm) _ _ hEnv hu

private theorem sid_bShpOK_loc {S : Setup} (sid : (sidT (ℓ := 0) (Pt := Empty) S).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sessionIdTy)
      (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sessionIdTy))
      ((Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0).eval (.cons sid (.cons s (.cons q .nil)))) :=
  bShpOK_bytesBot_of_leafLen (by decide) _ _
    (by rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> trivial)

private theorem handlePost_hon32_raw {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} (hsH : KiStHon32 s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) :
    ∀ v ∈ supportWhere (KiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) v.1 ∧
      KiStHon32 v.2 ∧
      (isSmallKeyIndQuery t = true → SmallTagKeyIndResp v.1) := by
  let f := keyIndCoreFuels S b
  let P_post : (Ty.prod ((pqKeyIndCodec S).R) shcrKindStTy).denote → Prop :=
    fun v => BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) v.1 ∧
      KiStHon32 v.2 ∧ (isSmallKeyIndQuery t = true → SmallTagKeyIndResp v.1)
  refine gsupp_hon_of_hr2_loc hw0 (raw' := shcr1KeyKindHandlePostCH S b) rfl
    (canonKiShcrHR2_post_eq S b hw0) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) (P := P_post) ?_
  unfold shcr1KeyKindHandlePostCH
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrKindHandlePostCH
  dsimp only
  refine dispatchKeyIndQ_hon_gsupp_loc S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t (P_hon := P_post)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .nat) (aop (.finVal S.N_id) .v0)
      (shcrInitPrin1KeyLeg f.M_on) (cert32_initPrin f.M_on) rfl rfl u s _ trivial hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_initPrin f.M_on)⟩
  · intro u _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .nat) (aop (.finVal S.N_id) .v0)
      (shcrCorruptLeg f.M_on) (cert32_corrupt f.M_on) rfl rfl u s _ trivial hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_corrupt f.M_on)⟩
  · intro u j htEq v hv
    obtain ⟨h1, h2, _⟩ := liftLeg_hon32 S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
      (shcrActiveGenSpkLeg S f.M_on) (cert32_genSpk S f.M_on) rfl rfl (u, j) s _ ⟨trivial, trivial⟩ hsH v hv
    exact ⟨h1, h2, fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm⟩
  · intro u j o _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .prod .nat (.prod .nat .nat))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)
      (cert32_genOpk f.M_on) rfl rfl (u, j, o) s _ ⟨trivial, trivial, trivial⟩ hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_genOpk f.M_on)⟩
  · intro u i bu htEq v hv
    let p := (initPayToNatE S.N_send_opk S .v0).eval (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)
        (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)) p :=
      ⟨trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateOPK u i bu) (htEq ▸ ht)).2.2⟩
    rw [wireEval_initArmPostKH_loc] at hv
    have hv' := certHon32OK_sound (cert32_initPost S f.M_on f.roCap true) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ v hv
    exact ⟨hv'.1, hv'.2, fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm⟩
  · intro u i bu htEq v hv
    let p := (initPayToNatE S.N_send_no_opk S .v0).eval (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)
        (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)) p :=
      ⟨trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateNoOPK u i bu) (htEq ▸ ht)).2.2⟩
    rw [wireEval_initArmPostKH_loc] at hv
    have hv' := certHon32OK_sound (cert32_initPost S f.M_on f.roCap false) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ v hv
    exact ⟨hv'.1, hv'.2, fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm⟩
  · intro k j o hd htEq v hv
    let p := (accPayToNatE S.N_opk S .v0).eval (.cons (k, j, o, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)
        (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)) p :=
      ⟨trivial, trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .acceptOPK k j o hd) (htEq ▸ ht)).2.2.2⟩
    rw [wireEval_accArmPostKH_loc] at hv
    have hv' := certHon32OK_sound (cert32_accPost S f.M_on f.roCap true) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ v hv
    have hEnv : EnvSmallVal (.cons p (.cons s .nil)) :=
      ⟨smallRespVal_of_not_hasKiR _ p (by decide), smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩
    exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (small_shcr_accPost S f.M_on f.roCap true)) _ _ hEnv hv⟩
  · intro k j l hd htEq v hv
    let p := (accPayToNatE S.N_no_opk S .v0).eval (.cons (k, j, l, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)
        (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)) p :=
      ⟨trivial, trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .acceptNoOPK k j l hd) (htEq ▸ ht)).2.2.2⟩
    rw [wireEval_accArmPostKH_loc] at hv
    have hv' := certHon32OK_sound (cert32_accPost S f.M_on f.roCap false) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ v hv
    have hEnv : EnvSmallVal (.cons p (.cons s .nil)) :=
      ⟨smallRespVal_of_not_hasKiR _ p (by decide), smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩
    exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (small_shcr_accPost S f.M_on f.roCap false)) _ _ hEnv hv⟩
  · intro sid _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0) (shcrTestLeg f.M_on)
      (cert32_test f.M_on) rfl (by decide) (_root_.ReductionDsl.sidV sid) s _ (sid_bShpOK_loc _ s _) hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_test f.M_on)⟩
  · intro sec htEq v hv
    have hsecB : BShpOK L_ki (PB 192) (⟨0, 1⟩ : BLin) sec :=
      bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (PB 192) sec (keyIndQ_respLeaf116508 (q := .roQuery sec) (htEq ▸ ht))
    rw [wireEval_roArmK_loc] at hv
    have hv' := certHon32OK_sound (cert32_roArm2 f.roCap) rfl (.cons sec (.cons s .nil)) ⟨hsecB, hsH, trivial⟩ v hv
    have hEnv : EnvSmallVal (.cons (t := PB 192) sec (.cons s .nil)) :=
      ⟨smallRespVal_of_not_hasKiR (PB 192) sec rfl, smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩
    exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (small_shcr_roArm2 f.roCap)) _ _ hEnv hv⟩
  · intro _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (A := .unit) (P := .unit) .unit (shcrRevDhLeg f.M_on)
      (cert32_revDh f.M_on) rfl rfl () s _ trivial hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_revDh f.M_on)⟩
  · intro sid _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)
      (cert32_revSess f.M_on) rfl (by decide) (_root_.ReductionDsl.sidV sid) s _ (sid_bShpOK_loc _ s _) hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_revSess f.M_on)⟩
  · intro sk htEq v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg
      cert32_regKey rfl rfl sk s ((pqKeyIndCodec S).qenc t)
      (bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (embedTy (_root_.SignalPqxdh.LegacyCosted.B 32)) sk (keyIndQ_respLeaf116508 (q := .registerKey sk) (htEq ▸ ht)))
      hsH v hv
    exact ⟨h1, h2, fun _ => h3 small_shcr_regKey⟩
  · intro u j _ v hv
    obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
      (shcrRevSpkLeg f.M_on) (cert32_revSpk f.M_on) rfl rfl (u, j) s _ ⟨trivial, trivial⟩ hsH v hv
    exact ⟨h1, h2, fun _ => h3 (small_shcr_revSpk f.M_on)⟩

private theorem handlePre_hon32_raw {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} (hsH : KiStHon32 s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) :
    ∀ v ∈ supportWhere (KiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      match v with
      | .inl (r, s') =>
          BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) r ∧
          KiStHon32 s' ∧
          (isSmallKeyIndQuery t = true → SmallTagKeyIndResp r)
      | .inr (_, pv, s') =>
          KiPauseHon32 pv ∧ KiStHon32 s' ∧ isSmallKeyIndQuery t = false := by
  let f := keyIndCoreFuels S b
  let P_pre : (Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))).denote → Prop :=
    fun v => match v with
      | .inl (r, s') =>
          BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) r ∧
          KiStHon32 s' ∧ (isSmallKeyIndQuery t = true → SmallTagKeyIndResp r)
      | .inr (_, pv, s') => KiPauseHon32 pv ∧ KiStHon32 s' ∧ isSmallKeyIndQuery t = false
  intro v hv
  have hv' : P_pre v := by
    refine gsupp_hon_of_hr2_loc hw0 (raw' := shcr1KeyKindHandlePreCH S b) rfl
      (canonKiShcrHR2_pre_eq S b hw0) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) (P := P_pre) ?_ v hv
    unfold shcr1KeyKindHandlePreCH
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrKindHandlePreCH
    dsimp only
    refine dispatchKeyIndQ_hon_gsupp_loc S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t (P_hon := P_pre)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro u _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .nat) (aop (.finVal S.N_id) .v0)
        (shcrInitPrin1KeyLeg f.M_on) (cert32_initPrin f.M_on) rfl rfl u s _ trivial hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_initPrin f.M_on)⟩
    · intro u _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .nat) (aop (.finVal S.N_id) .v0)
        (shcrCorruptLeg f.M_on) (cert32_corrupt f.M_on) rfl rfl u s _ trivial hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_corrupt f.M_on)⟩
    · intro u j htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, _⟩ := liftLeg_hon32 S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
        (shcrActiveGenSpkLeg S f.M_on) (cert32_genSpk S f.M_on) rfl rfl (u, j) s _ ⟨trivial, trivial⟩ hsH u' hu'
      exact ⟨h1, h2, fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm⟩
    · intro u j o _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .prod .nat (.prod .nat .nat))
        (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)
        (cert32_genOpk f.M_on) rfl rfl (u, j, o) s _ ⟨trivial, trivial, trivial⟩ hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_genOpk f.M_on)⟩
    · intro u i bu htEq w0 hw
      let p := (initPayToNatE S.N_send_opk S .v0).eval (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)
          (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)) p :=
        ⟨trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateOPK u i bu) (htEq ▸ ht)).2.2⟩
      rw [wireEval_initArmPreKH_loc] at hw
      have hw' := certHon32OK_sound (cert32_initPre S f.M_on f.roCap true) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ w0 hw
      rcases w0 with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
      · have hL := hw'.1 (r, s') rfl
        exact ⟨hL.1, hL.2, fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm⟩
      · have hR := hw'.2 (ch, pv, s') rfl
        exact ⟨hR.2.1, hR.2.2, by subst htEq; rfl⟩
    · intro u i bu htEq w0 hw
      let p := (initPayToNatE S.N_send_no_opk S .v0).eval (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)
          (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)) p :=
        ⟨trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateNoOPK u i bu) (htEq ▸ ht)).2.2⟩
      rw [wireEval_initArmPreKH_loc] at hw
      have hw' := certHon32OK_sound (cert32_initPre S f.M_on f.roCap false) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ w0 hw
      rcases w0 with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
      · have hL := hw'.1 (r, s') rfl
        exact ⟨hL.1, hL.2, fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm⟩
      · have hR := hw'.2 (ch, pv, s') rfl
        exact ⟨hR.2.1, hR.2.2, by subst htEq; rfl⟩
    · intro k j o hd htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      let p := (accPayToNatE S.N_opk S .v0).eval (.cons (k, j, o, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)
          (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)) p :=
        ⟨trivial, trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .acceptOPK k j o hd) (htEq ▸ ht)).2.2.2⟩
      rw [wireEval_accArmPostKH_loc] at hu'
      have hv' := certHon32OK_sound (cert32_accPost S f.M_on f.roCap true) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ u' hu'
      have hEnv : EnvSmallVal (.cons p (.cons s .nil)) :=
        ⟨smallRespVal_of_not_hasKiR _ p (by decide), smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩
      exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (small_shcr_accPost S f.M_on f.roCap true)) _ _ hEnv hu'⟩
    · intro k j l hd htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      let p := (accPayToNatE S.N_no_opk S .v0).eval (.cons (k, j, l, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)
          (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)) p :=
        ⟨trivial, trivial, trivial, bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .acceptNoOPK k j l hd) (htEq ▸ ht)).2.2.2⟩
      rw [wireEval_accArmPostKH_loc] at hu'
      have hv' := certHon32OK_sound (cert32_accPost S f.M_on f.roCap false) rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ u' hu'
      have hEnv : EnvSmallVal (.cons p (.cons s .nil)) :=
        ⟨smallRespVal_of_not_hasKiR _ p (by decide), smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩
      exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (small_shcr_accPost S f.M_on f.roCap false)) _ _ hEnv hu'⟩
    · intro sid _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
        (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0) (shcrTestLeg f.M_on)
        (cert32_test f.M_on) rfl (by decide) (_root_.ReductionDsl.sidV sid) s _ (sid_bShpOK_loc _ s _) hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_test f.M_on)⟩
    · intro sec htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      have hsecB : BShpOK L_ki (PB 192) (⟨0, 1⟩ : BLin) sec :=
        bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (PB 192) sec (keyIndQ_respLeaf116508 (q := .roQuery sec) (htEq ▸ ht))
      rw [wireEval_roArmK_loc] at hu'
      have hv' := certHon32OK_sound (cert32_roArm2 f.roCap) rfl (.cons sec (.cons s .nil)) ⟨hsecB, hsH, trivial⟩ u' hu'
      have hEnv : EnvSmallVal (.cons (t := PB 192) sec (.cons s .nil)) :=
        ⟨smallRespVal_of_not_hasKiR (PB 192) sec rfl, smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩
      exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (small_shcr_roArm2 f.roCap)) _ _ hEnv hu'⟩
    · intro _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (A := .unit) (P := .unit) .unit (shcrRevDhLeg f.M_on)
        (cert32_revDh f.M_on) rfl rfl () s _ trivial hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_revDh f.M_on)⟩
    · intro sid _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
        (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)
        (cert32_revSess f.M_on) rfl (by decide) (_root_.ReductionDsl.sidV sid) s _ (sid_bShpOK_loc _ s _) hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_revSess f.M_on)⟩
    · intro sk htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg
        cert32_regKey rfl rfl sk s ((pqKeyIndCodec S).qenc t)
        (bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (embedTy (_root_.SignalPqxdh.LegacyCosted.B 32)) sk (keyIndQ_respLeaf116508 (q := .registerKey sk) (htEq ▸ ht)))
        hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 small_shcr_regKey⟩
    · intro u j _ w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp_loc hw
      obtain ⟨h1, h2, h3⟩ := liftLeg_hon32 S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
        (shcrRevSpkLeg f.M_on) (cert32_revSpk f.M_on) rfl rfl (u, j) s _ ⟨trivial, trivial⟩ hsH u' hu'
      exact ⟨h1, h2, fun _ => h3 (small_shcr_revSpk f.M_on)⟩
  rcases v with ⟨r, s'⟩ | ⟨_, pv, s'⟩ <;> exact hv'

set_option linter.constructorNameAsVariable false in
private theorem resume_hon32_raw {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (hsH : KiStHon32 s) (hpH : KiPauseHon32 pv) (y : Bytes × Bytes) :
    ∀ v ∈ supportWhere (KiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) v.1 ∧ KiStHon32 v.2 := by
  intro v hv
  have hv' : v ∈ supportWhere (KiHonPull hw0)
      (wireEval (I := kiPrJ w hw0) (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b)))))
        (.cons s (.cons pv (.cons y .nil)))) := by
    rwa [← canonKiShcrHR2_res_eq S b hw0]
  let f := keyIndCoreFuels S b
  let y' : (Ty.prod (PB 32) (PB 1568)).denote := clampFixedVal (.prod (PB 32) (PB 1568)) y
  have hyShp : BShpOK L_ki (.prod (PB 32) (PB 1568)) ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) y' :=
    ⟨le_trans (List.length_take_le 32 y.1) (by decide), le_trans (List.length_take_le 1568 y.2) (by decide)⟩
  have hQ := queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) (clampPhase3 (shcr1KeyKindResumeCH S b))
  have hv0 := supportWhere_reSampC_sub_gsupp_hon hw0 _ hQ _ hv'
  have hC3 : canonX (clampPhase3 (pqPrimToAuthC (resume2G S f.M_on f.roCap))) =
      clampPhase3 (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap))) := by
    have hn : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.needsClamp (.prod (PB 32) (PB 1568)) = true := rfl
    unfold clampPhase3; simp only [hn, ↓reduceIte]
    change Comp.bind (.ret _) (canonX (compRename _ _)) = Comp.bind (.ret _) (compRename _ (canonX _))
    rw [canonX_compRename]
  have hw3 : wireEval (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b))))
      (.cons s (.cons pv (.cons y .nil))) =
    wireEval (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap)))
      (.cons s (.cons pv (.cons y' .nil))) := by
    rw [← canonX_eq_canonAuthPrimC, show shcr1KeyKindResumeCH S b = resume2G S f.M_on f.roCap from rfl,
      pqPrimToAuthC_clampPhase3, hC3]
    exact wireEval_clampPhase3 (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap))) s pv y
  have hv1 : v ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (wireEval (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap))) (.cons s (.cons pv (.cons y' .nil)))) :=
    hw3 ▸ hv0
  exact certHon32OK_sound (cert32_resume S f.M_on f.roCap) rfl
    (.cons s (.cons pv (.cons y' .nil))) ⟨hsH, hpH, hyShp, trivial⟩ v hv1

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 800000 in
/-- **Exported 32-byte honest-step & per-query `≤ hybridShcrAnsBudget S t` summary for `canonKiShcrHR2`**
(consumed by `ClampResp` to prove `RAMStage1ChainHonestRespAt` and honest coupling). -/
theorem kiShcr_honestStep32_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) :
    let hw0 := kiShcr_hw0 h.hw64; let Rd := canonKiShcrHR2 S b w hw0
    let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
    (∀ (x : Bytes × Bytes) v,
      v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.init (.cons x .nil)) → KiStHon32 v.2) ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        match v with
        | .inl (r, s') =>
            (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32 s'
        | .inr (_, pv, s') =>
            KiPauseHon32 pv ∧ KiStHon32 s' ∧ hybridShcrAnsBudget S t = 2 ^ 15) ∧
    (∀ pv s (t : KeyIndQuery S) (y : Bytes × Bytes),
      KiStHon32 s → KiPauseHon32 pv → hybridShcrAnsBudget S t = 2 ^ 15 →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32 v.2) ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32 v.2) := by
  refine ⟨fun x v hv => init_bShpOK32 S b (kiShcr_hw0 h.hw64) x v hv,
    fun s t hq hsH v hv hvg => ?_,
    fun pv s t y hsH hpH hBud v hv hvg => ?_,
    fun s t hq hsH v hv hvg => ?_⟩
  · have h32 := handlePre_hon32_raw (kiShcr_hw0 h.hw64) hsH (hq.trans hnQ) v hv
    rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
    · have hno := kiShcr_noDh_pre S b (kiShcr_hw0 h.hw64) s ((pqKeyIndCodec S).qenc t) hvg
      have hSh := keyIndRespShort_of_respBShp32 hno h32.1
      exact ⟨keyIndRespShort_encode_len_le_hybrid t hSh h32.2.2, h32.2.1⟩
    · refine ⟨h32.1, h32.2.1, ?_⟩
      cases t <;> simp [isSmallKeyIndQuery, hybridShcrAnsBudget] at h32 ⊢
  · have h32 := resume_hon32_raw (kiShcr_hw0 h.hw64) hsH hpH y v hv
    have hno := kiShcr_noDh_res S b (kiShcr_hw0 h.hw64) y v hvg
    have hSh := keyIndRespShort_of_respBShp32 hno h32.1
    rw [hBud]
    exact ⟨(keyIndResp_encode_len_le_18000 t hSh).trans (by decide), h32.2⟩
  · have h32 := handlePost_hon32_raw (kiShcr_hw0 h.hw64) hsH (hq.trans hnQ) v hv
    have hno := kiShcr_noDh_post S b (kiShcr_hw0 h.hw64) s ((pqKeyIndCodec S).qenc t) hvg
    have hSh := keyIndRespShort_of_respBShp32 hno h32.1
    exact ⟨keyIndRespShort_encode_len_le_hybrid t hSh h32.2.2, h32.2.1⟩

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32

