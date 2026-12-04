/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import

/-!
# `QueriesIn` lift lemmas for the Auth challenger lifts (`PqQueriesInLiftAuth`)

Untrusted. `QueriesIn` transport through `Comp.liftChal` (AuthHandshake) and
`AuthPrf.liftPrimComp` (AuthPrfBase), both `pqPrimIface → pqChalIface C` with queries routed
to `Sum.inl`; for use as `qin_tac [...]` lift lemmas.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Ty Comp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface pqChalIface ChallengerOracle) in
theorem qin_liftChal {C : ChallengerOracle} {U : (pqChalIface C).Tag → Prop}
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ t} (h : QueriesIn (fun g => U (Sum.inl g)) c) :
    QueriesIn U (c.liftChal (C := C)) := by
  induction c with
  | ret _ => trivial
  | bind _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | caseOpt _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | sample _ _ => trivial
  | query _ _ => exact h
  | iter _ _ _ ih => exact ih h
  | findM _ _ _ ih => exact ih h
  | anyM _ _ _ ih => exact ih h
  | mapM _ _ _ ih => exact ih h
  | consumeFirstM _ _ _ _ ih => exact ih h
  | foldM _ _ _ _ ih => exact ih h

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface pqChalIface ChallengerOracle) in
theorem qin_liftPrimComp {C : ChallengerOracle} {U : (pqChalIface C).Tag → Prop}
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ t} (h : QueriesIn (fun g => U (Sum.inl g)) c) :
    QueriesIn U (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c) := by
  induction c with
  | ret _ => trivial
  | bind _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | caseOpt _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | sample _ _ => trivial
  | query _ _ => exact h
  | iter _ _ _ ih => exact ih h
  | findM _ _ _ ih => exact ih h
  | anyM _ _ _ ih => exact ih h
  | mapM _ _ _ ih => exact ih h
  | consumeFirstM _ _ _ _ ih => exact ih h
  | foldM _ _ _ _ ih => exact ih h

end Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
