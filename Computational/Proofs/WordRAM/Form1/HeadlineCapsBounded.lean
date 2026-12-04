/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import

/-!
# `.Bounded` of the capped HeadlineRAM assumption adversaries (L5)

Untrusted, proofs only. Every assumption adversary `R ∘ A` of `HeadlineRAM.lean` is wrapped in the
trusted budget cap `capQ₀` with the classes and budgets of its `.Bounded` predicate, so it is
`.Bounded` for **every** transducer `R`, game codec `g` and game adversary `A`
(`isQueryBoundP_capQ`). These discharge the `sig.Bounded ∧ … ∧ int.Bounded` conjuncts of
`PqxdhKeyIndRAMδ` / `PqxdhAuth1KeyRAMδ`.
-/

public section

set_option autoImplicit false

open MainSecurity (GameWireCodec OracleRAMTransducer TwoStageRAMTransducer)
open SignalPqxdh.Security.RAM (ckAdvOf cpaAdvOf gdhAdvOf intAdvOf mkAdvOf shcrAdvOf sigAdvOf)

namespace Computational.Proofs.WordRAM.Form1.HeadlineCapsBounded

open OracleSpec OracleComp
open _root_.MainSecurity (OracleRAMTransducer TwoStageRAMTransducer GameWireCodec)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (isQueryBoundP_capQ)

variable {ι : Type} {G : OracleSpec ι}

theorem sigAdvOf_bounded (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_sig q_ddh q_prim : Nat) :
    (sigAdvOf w R g A q q_sig q_ddh q_prim).Bounded :=
  ⟨fun _ => isQueryBoundP_capQ _ _ _ _ 0, fun _ => isQueryBoundP_capQ _ _ _ _ 1,
    fun _ => isQueryBoundP_capQ _ _ _ _ 2⟩

theorem gdhAdvOf_bounded (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_ddh q_sig q_prim : Nat) :
    (gdhAdvOf w R g A q q_ddh q_sig q_prim).Bounded :=
  ⟨fun _ _ => isQueryBoundP_capQ _ _ _ _ 0, fun _ _ => isQueryBoundP_capQ _ _ _ _ 1,
    fun _ _ => isQueryBoundP_capQ _ _ _ _ 2⟩

theorem shcrAdvOf_bounded (w : Nat) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prim : Nat) :
    (shcrAdvOf w R g A q q_prim).Bounded :=
  ⟨fun _ _ => isQueryBoundP_capQ _ _ _ _ 0, fun _ _ _ => isQueryBoundP_capQ _ _ _ _ 0⟩

theorem ckAdvOf_bounded (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prim : Nat) :
    (ckAdvOf w R g A q q_prim).Bounded :=
  fun _ _ => isQueryBoundP_capQ _ _ _ _ 0

theorem mkAdvOf_bounded (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prf q_prim : Nat) :
    (mkAdvOf w R g A q q_prf q_prim).Bounded :=
  ⟨isQueryBoundP_capQ _ _ _ _ 0, isQueryBoundP_capQ _ _ _ _ 1⟩

theorem intAdvOf_bounded (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prf q_prim : Nat) :
    (intAdvOf w R g A q q_prf q_prim).Bounded :=
  ⟨isQueryBoundP_capQ _ _ _ _ 0, isQueryBoundP_capQ _ _ _ _ 1⟩

theorem cpaAdvOf_bounded (w : Nat) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prim : Nat) :
    (cpaAdvOf w R g A q q_prim).Bounded := by
  refine ⟨?_, fun _ _ => isQueryBoundP_capQ _ _ _ _ 0⟩
  simp only [cpaAdvOf]
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  exact isQueryBoundP_capQ _ _ _ _ 0

end Computational.Proofs.WordRAM.Form1.HeadlineCapsBounded
