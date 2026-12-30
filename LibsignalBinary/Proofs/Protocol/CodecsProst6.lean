/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64

/-!
# `prost::encoding` Spatial Framing & `ptsToU64` Split Helpers (`Protocol.CodecsProst6`)

Shared `Reaches` framing and 64-bit-to-32-bit `ptsTo` split lemmas retained for downstream
`Protocol` proofs in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails MachineRegs ptsTo ptsToU32 ptsToU64 regsOwn Reaches
  sepExists_sepConj_left sepConj_mono_right ptsTo_append
)

theorem reaches_pull_exists_from_2nd {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp} (hextract : rest ⊢ (∃ₛ x, Φ x) ∗ F)
    (hk : ∀ x, Reaches onExit pc (ctx ∗ regsOwn r ∗ (Φ x ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ∃ₛ x, Φ x ∗ (ctx ∗ regsOwn r ∗ F))
    (by rw [← sepExists_sepConj_left]
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x))

theorem reaches_pull_pure_from_2nd {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp} (hextract : rest ⊢ ⌜P⌝ ∗ F)
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ F) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn r ∗ F))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.pure_left hk)

theorem reaches_pull_pure_head2 {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {A B : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ (A ∗ B)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ ((⌜P⌝ ∗ A) ∗ B)) post :=
  reaches_pull_pure_from_2nd (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) hk

theorem reaches_pull_pure_after_sb {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {SB A B : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ (SB ∗ A ∗ B)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ (SB ∗ (⌜P⌝ ∗ A) ∗ B)) post :=
  reaches_pull_pure_from_2nd (by sep_perm) hk

theorem ptsToU64_0_split32 (p : BitVec 64) (_hbd : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32)
    (by simp [leBytes32])
  change ptsTo p .full (leBytes64 0#64) = _
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from rfl, h,
    show (leBytes32 0#32).length = 4 from rfl]; rfl

theorem ptsToU64_1_split32 (p : BitVec 64) (_hbd : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32)
    (by simp [leBytes32])
  change ptsTo p .full (leBytes64 1#64) = _
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl, h,
    show (leBytes32 1#32).length = 4 from rfl]; rfl

end LibsignalBinary.Proofs.Protocol.CodecsProst6
