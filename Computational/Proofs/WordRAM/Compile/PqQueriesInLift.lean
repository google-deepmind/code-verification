/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.QueriesInTac  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigProg -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh -- proof-setup: allow-public-import

/-!
# `QueriesIn` through the PQXDH lifting / renaming combinators (`PqQueriesInLift`)

Untrusted. `QueriesIn` transport lemmas for the recursive `Comp → Comp` combinators used by the
PQXDH kind-split reductions, for use as `qin_tac [...]` lift lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInLift

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Comp Iface Var)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapSamp mapSampH mapComp TagLift AtomicIface)
open _root_.ReductionDsl (pqAtomicSig pqAtomicOps)

theorem qin_compRename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U : I.Tag → Prop} {Γ Δ : List (Ty S)} {t : Ty S} {ξ : ∀ {a}, Var Γ a → Var Δ a}
    {c : Comp O I Γ t} (h : QueriesIn U c) : QueriesIn U (compRename ξ c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem qin_mapSamp {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) {U : A.toIface.Tag → Prop}
    {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) :
    QueriesIn U (mapSamp A (Γ := Γ) s) := by
  cases s <;> simp only [mapSamp, QueriesIn, and_self]

theorem qin_mapSampH {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} (A : AtomicIface T) {U : A.toIface.Tag → Prop}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    QueriesIn U (mapSampH A hsmp (Γ := Γ) s) := by
  revert hsmp s; rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩; intro hsmp; cases hsmp; exact qin_mapSamp A

theorem qin_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    {U : A.toIface.Tag → Prop} {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} {c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t}
    (h : QueriesIn (fun g => ∀ (Γ' : List (Ty pqAtomicSig)) e,
      QueriesIn U (tl.mapQuery (Γ := Γ') g e)) c) :
    QueriesIn U (mapComp tl c) := by
  induction c with
  | ret _ => trivial
  | sample s _ => exact qin_mapSampH A tl.hsmp s
  | query _ _ => exact h _ _
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface pqChalIface pqGapDhIface pqSigAndDdhIface
  ChallengerOracle) in
theorem qin_liftBase {C : ChallengerOracle} {U : (pqChalIface C).Tag → Prop}
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ t} (h : QueriesIn (fun g => U (Sum.inl g)) c) :
    QueriesIn U (SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase (C := C) c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqGapDhIface pqSigAndDdhIface) in
/-- The tag image of `liftGdhToSigDdh` / `liftGdhComp`. -/
@[expose] def gdhSigImg : pqGapDhIface.Tag → pqSigAndDdhIface.Tag
  | Sum.inl t => Sum.inl t
  | Sum.inr () => Sum.inr (Sum.inr ())

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqGapDhIface pqSigAndDdhIface) in
theorem qin_liftGdhToSigDdh {U : pqSigAndDdhIface.Tag → Prop}
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp pqxdhOps pqGapDhIface Γ t} (h : QueriesIn (fun g => U (gdhSigImg g)) c) :
    QueriesIn U (SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with g | ⟨⟩ <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqGapDhIface pqSigAndDdhIface) in
theorem qin_liftGdhComp {U : pqSigAndDdhIface.Tag → Prop}
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp pqxdhOps pqGapDhIface Γ t} (h : QueriesIn (fun g => U (gdhSigImg g)) c) :
    QueriesIn U (SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with g | ⟨⟩ <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

end Computational.Proofs.WordRAM.Compile.PqQueriesInLift
