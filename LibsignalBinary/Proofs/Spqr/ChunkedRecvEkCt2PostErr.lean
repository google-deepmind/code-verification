/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Shared Register & Nonzero Helpers (`ChunkedRecvEkCt2PostErr`)

Retains the shared `bv64_ofNat_ne_zero` and `reaches_intro_regs` helpers imported by
`LinkSpqrPanicsEkCt2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs regsOwn Reaches)

theorem bv64_ofNat_ne_zero {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at ht
  rw [Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem reaches_intro_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rb' : MachineRegs, rb' = rb →
      Reaches onExit pc (ctx ∗ regsOwn rb' ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  hk rb rfl

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
