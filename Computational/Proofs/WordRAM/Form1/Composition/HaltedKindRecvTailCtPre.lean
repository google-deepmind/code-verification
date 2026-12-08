/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RecvTailCtPre`, `TagFilterCt` body names in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter

/-! # Receive-tail ciphertext bound at the arm pre (`HaltedKindRecvTailCtPre`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stepArmPre_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (RecvTailCtPre)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe (recvTail_ctLe_of_qenc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter
  (tag_recvTailCtLe_of_prep_inr)

theorem recvTailCtPre_holds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop) :
    RecvTailCtPre S ℓ MP qep w n b qStart qs G := by
  intro m Γ' ρ4 hpre tail htag
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨⟨⟨-, -, t, ht, hq⟩, -⟩, htop, hpo, hinr, -⟩ :=
    (stepArmPre_cons (MP := mpArgsOfBundle MP) _ _ _ _ sh act po top ρ).1 hpre
  subst htop
  refine tag_recvTailCtLe_of_prep_inr (onlineClampedBudget b) qStart ρ act (hpo.symm.trans hinr) _
    (fun tail0 h0 => ?_) tail htag
  have hq' : (Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.e2eTargetGameCodecSat
      S ℓ Pt w).qenc t = .inr ((ρ.get .zero).1, .inr (.inr tail0)) := by rw [hq, ← h0]
  obtain ⟨h1, h2⟩ := recvTail_ctLe_of_qenc t ht hq'
  rcases tail0 with x | x | _
  · exact h1 x rfl
  · exact h2 x rfl
  · trivial

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre
