/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64

/-!
# Spatial `Reaches` Extraction Helpers (`Protocol.CodecsPksm2b`)

Small `Reaches`-level spatial combinators used by `CodecsPksm*` and `PoolAlloc4i5` for `P028`
(`PreKeySignalMessage::try_from`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2b

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit
  ptsTo_uninit_of_full bupd_frame_r sepConj_mono_left sepExists_sepConj_left
)

theorem reaches_with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rCur : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ rNow : MachineRegs, rNow = rCur → Reaches onExit pc (ctx ∗ regsOwn rNow ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rCur ∗ Rest) post := hk rCur rfl

theorem reaches_sep_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (Q : Prop) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ⌜Q⌝ ∗ F) (hk : Q → Reaches onExit pc F post) :
    Reaches onExit pc P post := Reaches.mono_pre hextract (Reaches.pure_left hk)

theorem reaches_sep_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (body : α → SepProp) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ AtomSep.sepExists body ∗ F)
    (hk : ∀ x, Reaches onExit pc (body x ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_; rw [sepExists_sepConj_left]; exact Reaches.exists_left hk

theorem reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (hlen : bs.length = len) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ F) post) :
    Reaches onExit pc P post := by
  have hu : ptsTo addr .full bs ⊢ |==> ptsToUninit addr len := by
    rw [← hlen]; exact ptsTo_uninit_of_full addr bs
  exact Reaches.mono_pre hextract
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left F hu) (bupd_frame_r _ F)) hk)

theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit addr len ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.materialize_uninit addr len hk)

end LibsignalBinary.Proofs.Protocol.CodecsPksm2b
