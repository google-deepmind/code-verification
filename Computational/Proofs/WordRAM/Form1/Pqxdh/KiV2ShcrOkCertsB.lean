/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkFastBase

/-!
# Split Kernel `kiOkC` Certificates — Resume, Finalize, & Legs (`KiV2ShcrOkCertsB`)

Untrusted proof module (`std3` axioms only). Isolates `ok_resume`, `ok_ro`, `ok_fin`, `ok_cd`,
`ok_empAvl`, and `ok_leg1`..`ok_leg4`, `ok_leg9`, `ok_leg11`..`ok_leg14` (plus `capOk`/`noFin`
checks; `ok_tp` is in `KiV2ShcrOkCertsD`) so every module stays `<= 60s` and `< 4.5 GB`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsB

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy)
open SignalPqxdh.AtomicLift (embedTy mapComp tlPrimKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (emptyRoAvlE shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg shcrInitPrin1KeyLeg
    shcrKindChDoneC shcrKindFinishC shcrRegKeyLeg shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg
    shcrTestLeg)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrKindResumeCH)
open AuthMkSimDynXEval (BLin)
open AuthSigValLev (tyLevCapOk)
open PqCanonKiShcrArms (KiSt)
open PqCanonKiShcrCerts (bytesBot csResume kiPauseShp kiS0 resume2G roArm2G stShpRaw)
open KiV2ShcrOkDef (bShpToLev kiOkC noFinTy)
open KiV2ShcrOkFastBase
  (clRecA_bind_fn clRecA_mapComp_fn clRecA_runAt2_fn clRecA_runAt3_fn clRecA_runAt6_fn
   cmRecA_bind_fn cmRecA_mapComp_fn cmRecA_runAt2_fn cmRecA_runAt3_fn cmRecA_runAt6_fn
   kiOkC_mapComp_of_fast kiOkC_of_fast tCapOk_eq)

theorem ok_ro : kiOkC [.hCap, .hCap] (.cons (⟨0, 1⟩ : BLin) (.cons stShpRaw .nil)) (roArm2G 0) = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold roArm2G
    simp only [clRecA_bind_fn, clRecA_runAt3_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold roArm2G
    simp only [cmRecA_bind_fn, cmRecA_runAt3_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_resume :
    kiOkC csResume (.cons stShpRaw (.cons (kiPauseShp 14563) (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (resume2G kiS0 0 0) = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold resume2G shcrKindResumeCH
    simp only [clRecA_bind_fn, clRecA_runAt3_fn, clRecA_runAt6_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold resume2G shcrKindResumeCH
    simp only [cmRecA_bind_fn, cmRecA_runAt3_fn, cmRecA_runAt6_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_fin :
    kiOkC [.kOn] (.cons stShpRaw (.cons () (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (shcrKindFinishC 0) = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold shcrKindFinishC
    simp only [clRecA_runAt3_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold shcrKindFinishC
    simp only [cmRecA_runAt3_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_cd : kiOkC [] (.cons stShpRaw (.cons () .nil)) shcrKindChDoneC = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold shcrKindChDoneC
    simp only [clRecA_runAt2_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold shcrKindChDoneC
    simp only [cmRecA_runAt2_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_empAvl : kiOkC [] .nil (.ret (emptyRoAvlE (Γ := []))) = true := by
  refine kiOkC_of_fast _ _ _ (by as_aux_lemma => kernel_rfl) rfl (by as_aux_lemma => kernel_rfl)

local macro "mkOkLeg" nm:ident k:term:max leg:term:max : command =>
  `(theorem $nm :
      kiOkC (List.replicate $k .kOn) (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ _) .nil))
        (mapComp tlPrimKeyInd $leg) = true :=
    kiOkC_mapComp_of_fast ($leg) (List.replicate $k .kOn) (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ _) .nil))
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl))

mkOkLeg ok_leg1 1 (shcrInitPrin1KeyLeg 0)
mkOkLeg ok_leg2 2 (shcrCorruptLeg 0)
mkOkLeg ok_leg3 6 (shcrActiveGenSpkLeg kiS0 0)
mkOkLeg ok_leg4 1 (shcrGenOpkLeg 0)
mkOkLeg ok_leg9 6 (shcrTestLeg 0)
mkOkLeg ok_leg11 0 (shcrRevDhLeg 0)
mkOkLeg ok_leg12 4 (shcrRevSessLeg 0)
mkOkLeg ok_leg13 0 shcrRegKeyLeg
mkOkLeg ok_leg14 2 (shcrRevSpkLeg 0)

theorem capOk_stRaw : tyLevCapOk KiSt (bShpToLev KiSt stShpRaw) = true := by
  rw [tCapOk_eq]; as_aux_lemma => kernel_rfl
theorem noFin_st : noFinTy KiSt = true := by decide +kernel
theorem noFin_initQ : noFinTy (embedTy initQTy) = true := by decide +kernel
theorem capOk_initQ :
    tyLevCapOk (embedTy initQTy) (bShpToLev (embedTy initQTy) (bytesBot ⟨0, 1⟩ (embedTy initQTy))) = true := by
  rw [tCapOk_eq]; as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsB
