/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux

/-!
# Counter-Zero `consumeMessageKey` Helper (`Calls0to4Prefix/Inv0to2.lean`)
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

open DY (Bytes)
open DY.Libsignal.TripleRatchet (RecvChain kdfCk consumeMessageKey maxForwardJumps u32Max)

theorem consumeMessageKey_zero_inv {c c' : RecvChain} {counter : UInt32} {seed : Bytes}
    (hidx : c.index = 0) (hcnt : counter.toNat = 0)
    (hcons : consumeMessageKey c counter = some (seed, c')) :
    seed = (kdfCk c.chainKey).2 ∧
    c' = { c with chainKey := (kdfCk c.chainKey).1, index := 1 } := by
  have hcnt0 : counter = 0 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using hcnt))
  subst hcnt0
  unfold consumeMessageKey at hcons
  rw [hidx] at hcons
  have hlt : ¬ ((0 : UInt32) < 0) := by decide
  have hjmp : ¬ (0 > maxForwardJumps) := by decide
  have hmax : (0 : UInt32) ≠ u32Max := by decide
  have hadd : (0 : UInt32) + 1 = 1 := rfl
  simp only [hlt, hmax, ↓reduceIte, Nat.sub_self, hjmp, hadd,
    DY.Libsignal.TripleRatchet.chainKeyAt, Option.some.injEq, Prod.mk.injEq] at hcons
  exact ⟨hcons.1.symm, hcons.2.symm⟩

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

end
