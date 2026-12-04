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

/-!
# Receive-tail ciphertext bound at the arm pre (`HaltedKindRecvTailCtPre`, #67 H-B)

Untrusted, proofs only. Discharges `RecvTailCtPre` (the `hCt` premise of the step assembly) for
every reach-side predicate `G`, from a `prep`-tag filter fact `TagFilterCt` (an `inr` result of
`prep` carries the wire-filtered step query, whose ciphertexts are no longer than the unfiltered
ones; KIT-R's `HaltedKindPrepTagFilter`).

* `tagFilterCt_holds`: `TagFilterCt` from `tag_recvTailCtLe_of_prep_inr`.
* `recvTailCtPre_holds`: **`hCt`**, unconditional, for every `G`.

* `recvTailCtPre_of_tagFilter`: at the arm pre, the step query `sq` has `qenc t = .inr (idx, sq)`
  with `|encode t| ≤ sessionIOBound ℓ qep n`, so QF's `recvTail_ctLe_of_qenc` bounds its
  receive-tail ciphertexts; `TagFilterCt` transfers the bound to the arm tag.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open _root_.ReductionDsl (Env Ty atomicSig)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stepCtx activeT armCtx
  topE prepE tagE StepArmPre stepArmPre_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailCtLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (StepPre)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (RecvTailCtPre)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe (recvTail_ctLe_of_qenc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter
  (tag_recvTailCtLe_of_prep_inr)

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

/-- The `prep`-tag filter fact: an `inr` result of `prep` has an arm tag whose receive-tail
ciphertexts are bounded whenever those of the step query are. -/
@[expose] def TagFilterCt (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (b : QueryBudget)
    (qSt : ℕ) : Prop :=
  ∀ (Γ' : List (Ty (atomicSig ℓ Pt))) (ρ : Env (stepCtx S ℓ Pt Γ')) (act : (activeT S ℓ Pt).denote),
    (prepE (MP := mpArgsOfBundle MP) Γ' b qSt).eval
        (.cons ((topE (MP := mpArgsOfBundle MP) Γ').eval ρ) ρ) = .inr act →
    ∀ Wc : ℕ, (∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0) →
      ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe ℓ Pt Wc tail

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`hCt`.** `RecvTailCtPre` for every `G`, from the `prep`-tag filter fact. -/
theorem recvTailCtPre_of_tagFilter (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (hTF : TagFilterCt S ℓ MP (onlineClampedBudget b) qStart) :
    RecvTailCtPre S ℓ MP qep w n b qStart qs G := by
  intro m Γ' ρ4 hpre tail htag
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hP, htop, hpo, hinr, -⟩ :=
    (stepArmPre_cons (MP := mpArgsOfBundle MP) _ _ _ _ sh act po top ρ).1 hpre
  obtain ⟨⟨-, -, t, ht, hq⟩, -⟩ := hP
  subst htop
  refine hTF Γ' ρ act (hpo.symm.trans hinr) _ (fun tail0 h0 => ?_) tail htag
  have hq' : (Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.e2eTargetGameCodecSat
      S ℓ Pt w).qenc t = .inr ((ρ.get .zero).1, .inr (.inr tail0)) := by
    rw [hq, ← h0]
  obtain ⟨h1, h2⟩ := recvTail_ctLe_of_qenc t ht hq'
  rcases tail0 with x | x | x
  · exact h1 x rfl
  · exact h2 x rfl
  · trivial

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- The `prep`-tag filter fact holds (KIT-R's `tag_recvTailCtLe_of_prep_inr`). -/
theorem tagFilterCt_holds (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (b : QueryBudget)
    (qSt : ℕ) : TagFilterCt S ℓ MP b qSt :=
  fun _ ρ act h => tag_recvTailCtLe_of_prep_inr b qSt ρ act h

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`hCt`** (unconditional): `RecvTailCtPre` holds for every reach-side predicate `G`. -/
theorem recvTailCtPre_holds (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop) :
    RecvTailCtPre S ℓ MP qep w n b qStart qs G :=
  recvTailCtPre_of_tagFilter S ℓ MP qep w n b qStart qs G
    (tagFilterCt_holds S ℓ MP (onlineClampedBudget b) qStart)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre
