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
# Split Kernel `tryPause` Certificate (`KiV2ShcrOkCertsD`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy)
open SignalPqxdh.AtomicLift (embedTy)
open PqCanonKiShcrArms (tryPauseC)
open PqCanonKiShcrCerts (bytesBot csInitPost csTryPause initArmPost2G kiS0 stShpRaw)
open KiV2ShcrOkDef (kiOkC kiOkMeta)
open KiV2ShcrOkFastBase
  (cmRecA_bind_fn cmRecA_caseSum_fn cmRecA_mapComp_fn cmRecA_runAt2_fn cmRecA_runAt4_fn
   kiOkC_mapComp_of_fast kiOkMeta_of_fast)

theorem ok_tp (opk : Bool) :
    kiOkC csTryPause (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (tryPauseC kiS0 0 opk) = true := by
  cases opk
  · exact kiOkC_mapComp_of_fast
      (PqCanonKiShcrCerts.tryPauseBody kiS0 0 false)
      csTryPause (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact kiOkC_mapComp_of_fast
      (PqCanonKiShcrCerts.tryPauseBody kiS0 0 true)
      csTryPause (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)

theorem ok_initPost_meta (opk : Bool) :
    kiOkMeta csInitPost (initArmPost2G kiS0 0 0 opk) = true := by
  refine kiOkMeta_of_fast _ _ ?_
  unfold initArmPost2G
  simp only [cmRecA_bind_fn, cmRecA_caseSum_fn, cmRecA_runAt2_fn, cmRecA_runAt4_fn, cmRecA_mapComp_fn]
  cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD
