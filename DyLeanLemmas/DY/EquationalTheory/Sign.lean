/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import DY.EquationalTheory.Sign
import all DY.EquationalTheory.Sign

public section

theorem DY.Signature.vk.attackerKnowledge_pred
    [DY.BytesFunctor] [DY.BytesFunctor.Has DY.Signature.SubF]
    (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Signature.vk.attackerKnowledge.pred p out =
      (∃ sk, out = DY.Signature.vk sk ∧ p sk) := by rfl

theorem DY.Signature.sign.attackerKnowledge_pred
    [DY.BytesFunctor] [DY.BytesFunctor.Has DY.Signature.SubF]
    (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Signature.sign.attackerKnowledge.pred p out =
      (∃ sk nonce msg, out = DY.Signature.sign sk nonce msg ∧ p sk ∧ p nonce ∧ p msg) := by rfl

theorem DY.Signature.Vk.SubF.length_eq_1 :
    ∀ [DY.BytesFunctor] (x : DY.Signature.Vk.SubF DY.Bytes)
      (x_1 :
      (y : DY.Bytes) → autoParam (sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x) DY.Bytes.PartialFunction._auto_1 → Nat),
      x.length @x_1 = 32 :=
  @_root_.DY.Signature.Vk.SubF.length.eq_1

theorem DY.Signature.Sign.SubF.length_eq_1 :
    ∀ [DY.BytesFunctor] (x : DY.Signature.Sign.SubF DY.Bytes)
      (x_1 :
      (y : DY.Bytes) → autoParam (sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x) DY.Bytes.PartialFunction._auto_1 → Nat),
      x.length @x_1 = 64 :=
  @_root_.DY.Signature.Sign.SubF.length.eq_1

end
