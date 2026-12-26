/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXFastBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh

/-! # Whole-Arm `Gdh` `decide +kernel` DX Certificates (`KiV2SigGdhDXGdh`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (corruptB liftGdhToSigDdh registerGdhB revealB
  revealSpkB testB wrapBase2 wrapSim2)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdhKindGenOpkLeg gdhKindInitPrinLeg
  gdhWrapDelegNoFgLeg)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (gdhKindAcceptNoOpkSessLegH
  gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH gdhKindInitiateSessLegH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels gdhLift1Key
  liftGdhAtomic)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH)
open AuthMkSimDynXEval (BLin BShp DXRes EnvBShp FuelPoly LoopCapTag guardB popCap)
open KiV2SigGdhCerts (kiAF)
open KiV2SigGdhDXBase
  (KiArmCert accQRawShp compLoopCaps_mapG compLoopCaps_mapL declShp fgShp gdh1Shp initQRawShp
   kiArmCert_mk kiCertOK kiCertOK_mapG kiCertOK_mapL kiF0 kiS0 liftGdhComp_eq_liftGdhToSigDdh
   mapG mapL noUnsupB noUnsupB_of_erase paShp polyFin polyLe polyOn respShp simShp)
open KiV2SigGdhDXFastBase
  (cNoDhRecL capsERecL capsRec capsRec_eq cdRecL eNoDhRecL edRecL eraseRec_congr inRangeRecL
   kiCertOK_mapL_of_fast legQueryResKi legSampResKi ltJoin ltLe noUnsupRecL_eq obind obind_congr)
open KiV2SigGdhEraseGdh
  (caps_gdhAccNoOpk caps_gdhAccOpk caps_gdhIni erase_gdhAccNoOpk erase_gdhAccOpk erase_gdhIni)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open _root_.ReductionDsl (Comp Ty)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqxdhOps)

/-! ## `pqGapDhIface`-Specialized Fused Evaluators (`cdRecG` / `noDh` / `inRange` / `noUnsup`) -/

private noncomputable def cdRecG {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface
    (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun e cs sh => edRecL e cs sh)
    (fun _ _ fc fk cs sh =>
      obind (fc cs sh) fun rc => obind (fk rc.2.2 (.cons rc.2.1 sh)) fun rk =>
        some (rc.1.add rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd cs sh =>
      obind (edRecL b cs sh) fun rb => obind (fc rb.2.2 sh) fun rc => obind (fd rc.2.2 sh) fun rd =>
        some (rb.1.add (rc.1.max rd.1), ltJoin t rc.2.1 rd.2.1, rd.2.2))
    (fun {_ a b} e _ _ fn fs cs sh =>
      obind (edRecL e cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), ltJoin b rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ u} e _ _ fl fr cs sh =>
      obind (edRecL e cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), ltJoin u rl.2.1 rr.2.1, rr.2.2))
    (fun s _ cs _ => legSampResKi s cs)
    (fun g e cs sh => match g, e with
      | .inl pt, e => legQueryResKi (.inl pt) e cs sh
      | .inr (), e => legQueryResKi (.inr (.inr ())) e cs sh)
    (fun {_ a} _ e _ fb cs sh =>
      obind (popCap cs) fun pc => obind (edRecL e pc.2 sh) fun re =>
        obind (fb re.2.2 (.cons re.2.1 sh)) fun rb0 =>
          let inv := ltJoin a re.2.1 rb0.2.1
          obind (fb re.2.2 (.cons inv sh)) fun rb =>
            obind (guardB (ltLe a rb.2.1 inv)) fun _ =>
              obind (rb.1.mulTag pc.1) fun m => some (re.1.add m, inv, rb.2.2))
    (fun {_ a} _ l _ fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, rl.2.1, rp.2.2))
    (fun {_ a} _ l _ fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, (), rp.2.2))
    (fun {_ a _} _ l _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (ff rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rf =>
          obind (rf.1.mulTag pc.1) fun m => some (rl.1.add m, rf.2.1, rf.2.2))
    (fun {_ t0} _ l _ mk fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rp =>
          obind (edRecL mk rp.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rm =>
            obind ((rp.1.add rm.1).mulTag pc.1) fun m =>
              some (rl.1.add m, ((), ltJoin t0 rl.2.1 rm.2.1), rm.2.2))
    (fun {_ a u} _ l z _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl => obind (edRecL z rl.2.2 sh) fun rz =>
        obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let inv := ltJoin u rz.2.1 rf0.2.1
          obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons inv sh))) fun rf =>
            obind (guardB (ltLe u rf.2.1 inv)) fun _ =>
              obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    Γ t c

private theorem cdRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    cdRecL (liftGdhToSigDdh c) false cs sh = cdRecG c cs sh := by
  induction c generalizing cs with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | bind _ _ ih1 ih2 =>
    exact obind_congr (ih1 cs sh) fun rc => obind_congr (ih2 rc.2.2 (.cons rc.2.1 sh)) fun _ => rfl
  | ite _ _ _ ih1 ih2 =>
    exact obind_congr rfl fun rb => obind_congr (ih1 rb.2.2 sh) fun rc => obind_congr (ih2 rc.2.2 sh) fun _ => rfl
  | @caseOpt _ a _ _ _ _ ih1 ih2 =>
    exact obind_congr rfl fun re => obind_congr (ih1 re.2.2 sh) fun rn =>
      obind_congr (ih2 rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun _ => rfl
  | caseSum _ _ _ ih1 ih2 =>
    exact obind_congr rfl fun re => obind_congr (ih1 re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      obind_congr (ih2 rl.2.2 (.cons re.2.1.2 sh)) fun _ => rfl
  | iter _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun re =>
      obind_congr (ih re.2.2 (.cons re.2.1 sh)) fun rb0 =>
        obind_congr (ih re.2.2 (.cons (ltJoin _ re.2.1 rb0.2.1) sh)) fun _ => rfl
  | @findM _ a _ _ _ ih | @anyM _ a _ _ _ ih | @mapM _ a _ _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun rl =>
      obind_congr (ih rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun _ => rfl
  | @consumeFirstM _ t0 _ _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun rl =>
      obind_congr (ih rl.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun _ => rfl
  | @foldM _ a u _ _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun rl => obind_congr rfl fun rz =>
      obind_congr (ih rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
        obind_congr (ih rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons (ltJoin u rz.2.1 rf0.2.1) sh))) fun _ => rfl

private noncomputable def cNoDhRecG {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun e => eNoDhRecL e)
    (fun _ _ a b => a && b)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun _ _ => true)
    (fun g e => match g with
      | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
      | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
      | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr () => eNoDhRecL e
      | .inl _ => true)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ l _ mk p => eNoDhRecL l && p && eNoDhRecL mk)
    (fun _ l z _ f => eNoDhRecL l && eNoDhRecL z && f)
    Γ t c

private theorem cNoDhRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    cNoDhRecL (liftGdhToSigDdh c) = cNoDhRecG c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 => exact congrArg₂ (· && ·) i1 i2
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl i1) i2
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1 =>
    exact congrArg₂ (· && ·) rfl i1
  | consumeFirstM _ _ _ _ i1 => exact congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl i1) rfl
  | foldM _ _ _ _ i1 => exact congrArg₂ (· && ·) rfl i1

private noncomputable def inRangeRecG {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ => true)
    (fun g _ => match g with
      | .inl (.sigSign m) | .inl (.sigVerify m) => m.val.ble CanonComp.tightWidths.sig.val
      | .inl (.hkdfDerive96 m) => m.val.ble CanonComp.tightWidths.hkdf.val
      | _ => true)
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b)
    (fun _ _ _ _ b => b) (fun _ _ _ _ b => b)
    Γ t c

private theorem inRangeRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    inRangeRecL (liftGdhToSigDdh c) = inRangeRecG c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) i1 i2
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
  | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1

private noncomputable def noUnsupRecG {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ a => (capsERecL a).isEmpty)
    (fun g _ => match g with
      | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
      | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
      | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr () => true
      | .inl _ => false)
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b)
    (fun _ _ _ _ b => b) (fun _ _ _ _ b => b)
    Γ t c

private theorem noUnsupRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    noUnsupB (liftGdhToSigDdh c) = noUnsupRecG c := by
  rw [noUnsupRecL_eq]
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) i1 i2
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
  | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1

private theorem kiCertOK_mapG_of_fast {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {cs : List LoopCapTag} {sh : EnvBShp (embedCtx Γ)} {out : BShp (embedTy t)} {fp : FuelPoly}
    (c : Comp pqxdhOps pqGapDhIface Γ t)
    (h : (match cdRecG c cs sh with
          | some r => r.2.2.isEmpty && ltLe t r.2.1 out && polyLe r.1 fp && cNoDhRecG c && inRangeRecG c
          | none => false) = true) :
    kiCertOK false cs sh out fp (mapG c) = true := by
  refine kiCertOK_mapL_of_fast false (liftGdhToSigDdh c) ?_
  rw [cdRecG_eq, cNoDhRecG_eq, inRangeRecG_eq]
  exact h

/-! ## Whole-Arm `Gdh` Certificates -/

local macro "mkGdhArm" nm:ident sh:term:max cs:term:max fn:term:max : command =>
  `(theorem $nm (f : KeyIndKFuels) :
      KiArmCert (.cons gdh1Shp (.cons $sh .nil)) (respShp, gdh1Shp) polyOn (kiAF f) f.kOff (mapL ($fn f.kOn)) := by
    refine kiArmCert_mk $cs (kiCertOK_mapL false (c := $fn f.kOn) (c0 := $fn 0) (eraseRec_congr rfl) ?_) ?_
    · refine kiCertOK_mapL_of_fast false ($fn 0) ?_
      as_aux_lemma => kernel_rfl
    · rw [compLoopCaps_mapL _ (noUnsupRecL_eq _ ▸ rfl), capsRec_eq]
      repeat first | exact trivial | refine ⟨le_rfl, ?_⟩)

mkGdhArm arm_gdhInitP none [.kOn] gdhKindInitPrinLeg
mkGdhArm arm_gdhCorrupt none [.kOn, .kOn]
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB M bSt u))
mkGdhArm arm_gdhSpk (none, none) (List.replicate 4 .kOn) gdhKindGenSpkLegH
mkGdhArm arm_gdhOpk (none, (none, none)) [.kOn] gdhKindGenOpkLeg

set_option maxRecDepth 4096 in
theorem arm_gdhIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    KiArmCert (.cons (gdh1Shp, fgShp) (.cons initQRawShp .nil)) (respShp, (gdh1Shp, fgShp)) polyOn
      (kiAF f) f.kOff (mapL (gdhKindInitiateSessLegH S f opk)) := by
  refine kiArmCert_mk (List.replicate 11 .kOn ++ [.kRo] ++ List.replicate 7 .kOn)
    (kiCertOK_mapL true (c := gdhKindInitiateSessLegH S f opk)
      (c0 := gdhKindInitiateSessLegH kiS0 kiF0 opk) (erase_gdhIni S f opk) ?_) ?_
  · refine kiCertOK_mapL_of_fast true (gdhKindInitiateSessLegH kiS0 kiF0 opk) ?_
    cases opk <;> (as_aux_lemma => kernel_rfl)
  · have hU : noUnsupB (gdhKindInitiateSessLegH kiS0 kiF0 opk) = true := by
      rw [noUnsupRecL_eq]; cases opk <;> (as_aux_lemma => kernel_rfl)
    rw [compLoopCaps_mapL _ (noUnsupB_of_erase (erase_gdhIni S f opk) hU), caps_gdhIni]
    repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩

local macro "mkGdhSess" nm:ident cs:term:max fn:term:max her:ident hcp:ident : command =>
  `(set_option maxRecDepth 4096 in
    theorem $nm (S : Setup) (f : KeyIndKFuels) :
        KiArmCert (.cons (gdh1Shp, fgShp) (.cons accQRawShp .nil)) (respShp, (gdh1Shp, fgShp)) polyOn
          (kiAF f) f.kOff (mapL ($fn S f)) := by
      refine kiArmCert_mk $cs (kiCertOK_mapL true (c := $fn S f) (c0 := $fn kiS0 kiF0) ($her S f) ?_) ?_
      · refine kiCertOK_mapL_of_fast true ($fn kiS0 kiF0) ?_
        as_aux_lemma => kernel_rfl
      · have hU : noUnsupB ($fn kiS0 kiF0) = true := by
          rw [noUnsupRecL_eq]; as_aux_lemma => kernel_rfl
        rw [compLoopCaps_mapL _ (noUnsupB_of_erase ($her S f) hU), ($hcp)]
        repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩)

mkGdhSess arm_gdhAccNoOpk (List.replicate 6 .kOn ++ [.kRo, .kOn, .kOn])
  gdhKindAcceptNoOpkSessLegH erase_gdhAccNoOpk caps_gdhAccNoOpk
mkGdhSess arm_gdhAccOpk (List.replicate 7 .kOn ++ [.kRo, .kOn, .kOn, .kOn, .kRo, .kOn, .kOn, .kOn])
  gdhKindAcceptOpkSessLegH erase_gdhAccOpk caps_gdhAccOpk

mkGdhArm arm_gdhTest (declShp 32 1568 _) (List.replicate 6 .kOn)
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB M bSt sid))
mkGdhArm arm_gdhReveal (declShp 32 1568 _) (List.replicate 4 .kOn)
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB M bSt sid))

theorem arm_gdhReg (f : KeyIndKFuels) :
    KiArmCert (.cons gdh1Shp (.cons (⟨116508, 0⟩ : BLin) .nil)) (respShp, gdh1Shp) polyOn
      (kiAF f) f.kOff
      (mapL (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) := by
  refine kiArmCert_mk (guard := true) [] ?_ ?_
  · refine kiCertOK_mapL_of_fast true (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)) ?_
    as_aux_lemma => kernel_rfl
  · have hU : noUnsupB (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)) = true := by
      rw [noUnsupRecL_eq]; as_aux_lemma => kernel_rfl
    rw [compLoopCaps_mapL _ hU, capsRec_eq]
    trivial

mkGdhArm arm_gdhRevSpk (none, none) [.kOn, .kOn]
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB M bSt x))

set_option maxRecDepth 4096 in
theorem arm_gdhFin (S : Setup) (f : KeyIndKFuels) :
    KiArmCert (.cons (paShp, simShp) (.cons () .nil)) (⟨32, 0⟩ : BLin) polyFin (kiAF f)
      (f.kOn + f.kOff) (pqSigDdhToAuthC (liftGdhAtomic gdhLift1Key (gdhFinishKH S f))) := by
  dsimp only [liftGdhAtomic, gdhLift1Key]
  rw [liftGdhComp_eq_liftGdhToSigDdh]
  change KiArmCert _ _ _ _ _ (mapG (gdhFinishKH S f))
  refine kiArmCert_mk ([.kDh, .kDh] ++ List.replicate 6 .kOn ++ List.replicate 6 .kDh)
    (kiCertOK_mapG false (c := gdhFinishKH S f) (c0 := gdhFinishKH kiS0 kiF0)
      (eraseRec_congr rfl) ?_) ?_
  · refine kiCertOK_mapG_of_fast (gdhFinishKH kiS0 kiF0) ?_
    as_aux_lemma => kernel_rfl
  · let d := min f.kOn S.N_dh
    let s := min f.kOn S.N_sess_tot
    rw [compLoopCaps_mapG _ (noUnsupRecG_eq _ ▸ rfl), capsRec_eq,
      show capsRec (gdhFinishKH S f) =
        [f.kOff, f.kOff, d, d, d, f.kOn, s, d, f.kOff, f.kOff, f.kOff, f.kOff, f.kOff, f.kOff] from rfl]
    repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩ |
      refine ⟨Nat.le_add_left _ _, ?_⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh
